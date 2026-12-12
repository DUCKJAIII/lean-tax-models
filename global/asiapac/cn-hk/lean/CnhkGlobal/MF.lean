import CnhkGlobal.Model
import CnhkGlobal.Y2026.Model
import CnhkGlobal.Periods
import CnhkGlobal.Cover
import CnhkGlobal.CxeConcepts
import CnhkGlobal.PersonalAssessment
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CN-HK: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Hong Kong, Inland Revenue Ordinance (Cap. 112).

* Household `rentalIncome`: property tax at the standard rate of 15 % on the net assessable value, the rent less the 20 % statutory allowance for repairs and outgoings (s. 5 (1), 5B (2)).
* Adults' `selfEmployment`: profits tax of an unincorporated business (s. 14), after mandatory self-employed MPF deduction under s. 16AA and Schedule 3B (Cap. 485 s. 7C), two-tiered: 7.5 % on the first HKD 2,000,000 of assessable profits and 15 % on the rest (s. 14 (2) (b), Schedule 8A s. 2), per person; reduced in 2025/26 by 100 % up to HKD 3,000 under s. 100 (2) and Schedule 43 item 2 (Ord. No. 2 of 2026 s. 6).
* Part 7 Personal Assessment (`CnhkGlobal.PersonalAssessment`): rational election under ss. 40B-43 and s. 100 (4)-(5) aggregating Parts 2, 3 and 4 income with Part 4A deductions, Part 4 business losses and Part 5 allowances whenever advantageous (`optimalTotal < schedularTotal`).
* Company `dividendsReceived`: s. 26 (a): dividends from a corporation chargeable to profits tax are not included in assessable profits.
* Interest and dividends of individuals stay untaxed (no tax on them in Hong Kong).

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace CnhkGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let c := m.route g
  let c0 := prev.foldl (fun c (i, d) => addWages c i d) c
  jsonIncomeTax (m.pit args (adds.foldl (fun c (i, d) => addWages c i d) c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  let p := PersonalAssessment.paramsOf m
  (let x := h.rentalIncome
   if 0 < x then
     [charge .pit "Property tax" x (fun y => pct 8000 (pos y)) (fun y => pct 1500 y)
       (event := "household rent") (statute := "IRO (Cap. 112) s. 5 (1), (1A) (b) (ii), 5B (2) (15 % of the rent less 20 %)")]
   else [])
  ++ (h.adults.zipIdx.filterMap fun (a, i) => PersonalAssessment.unincorporatedProfitsCharge p h i a)

-- provenance: property (every MF household statutory charge satisfies Charge.WF)
theorem charges_wf (m : GlobalModel) (args : List String) (g : CanonGlobal) :
    ∀ c ∈ charges m args g, c.WF := by
  intro c hc
  unfold charges at hc
  split at hc
  · simp at hc
  · simp only [List.mem_append] at hc
    rcases hc with hProp | hProf
    · split at hProp
      · simp only [List.mem_singleton] at hProp; subst hProp; exact charge_wf ..
      · simp at hProp
    · simp only [List.mem_filterMap] at hProf
      obtain ⟨⟨a, i⟩, _, hEq⟩ := hProf
      exact PersonalAssessment.unincorporatedProfitsCharge_wf _ _ _ _ c hEq

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (_m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) ((if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

def dropDivs (g : CanonGlobal) (ex : Int) : CanonGlobal :=
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        let ex := if g.entity == .company then exemptDivs m g else 0
        if ex ≤ 0 then f.run a g p else f.run a (dropDivs g ex) p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map (wrapCit m) ++ [family m, PersonalAssessment.family m] }

-- base: CnhkGlobal.Cover.dated
def before : DatedModel := CnhkGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end CnhkGlobal.MF
