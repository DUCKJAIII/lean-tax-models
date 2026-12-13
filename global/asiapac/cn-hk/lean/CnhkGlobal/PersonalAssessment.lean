import CnhkGlobal.Salaries
import CnhkGlobal.Corporate
import CnhkGlobal.Capital
import CnhkGlobal.Y2026.PitLine
import TaxKernel.Global
import TaxKernel.WellFormed

/-!
# Hong Kong SAR: Personal Assessment (Inland Revenue Ordinance, Cap. 112, Part 7, ss. 40B-43 & s. 100 (4)-(5))

Personal Assessment (Part 7) is a statutory relief election (not a separate levy) allowing an eligible individual aged
18 or above (s. 41 (1)), or a married couple not living apart where both spouses have assessable income (s. 41 (1A)),
to aggregate:
* **s. 42 (1) (a) (ii) & proviso**: net assessable value of let properties under Part 2 (80 % of net rent after
  owner-paid rates and irrecoverable rent, ss. 5 (1A), 5B, 7C), less interest payable on money borrowed to produce that
  rental income (capped at that property's net assessable value);
* **s. 42 (1) (b)**: net assessable income from employment and pensions under Part 3 (ss. 8, 12 (1));
* **s. 42 (1) (c)**: assessable profits of unincorporated businesses under Part 4 (s. 14, after mandatory self-employed
  MPF contributions under s. 16AA (1)-(2) and Sch. 3B);

and then deduct:
* **s. 42 (2) (a)**: Part 4A concessionary deductions (s. 26C approved charitable donations up to 35 %, s. 26D elderly
  residential care expenses, s. 26E home loan interest, s. 26G employee mandatory retirement contributions excluding any
  Part 4 overlap, s. 26K VHIS premiums, ss. 26O/26S/26U QDAP and TVC up to $60,000, ss. 26X-26Y domestic rents);
* **s. 42 (2) (b) & (5)-(6)**: current-year Part 4 unincorporated business losses (and brought-forward PA losses), with
  inter-spouse set-off of excess deductions and losses on a joint assessment (s. 42 (5) (a) (ii), (b) (ii), (c) (ii),
  s. 42 (10));
* **s. 42A (1)**: Part 5 personal allowances (Sch. 4: basic s. 28, personal disability s. 28A, married person's s. 29,
  dependent parents/grandparents ss. 30/30A, dependent siblings s. 30B, child s. 31, disabled dependant s. 31A, single
  parent s. 32).

Tax on the Personal Assessment (`s. 43 (1), (1A)`) is the lesser of Schedule 2 progressive rates on net chargeable
income and Schedule 1 (a) two-tiered standard rates (15 % on the first $5,000,000, 16 % on the remainder) on reduced
total income before allowances, reduced under **s. 100 (4) and Schedule 43 item 3** (100 % up to $3,000 per Personal
Assessment in 2025/26; $0 in 2026/27). On a joint married election (`s. 41 (1A)`), the reduced tax is apportioned
between the spouses in proportion to their respective reduced total incomes (`s. 43 (2B)`, `s. 100 (5)`).

Following the Inland Revenue (Amendment) (No. 4) Ordinance 2018 (Ord. No. 32 of 2018), married spouses not living apart
may elect Personal Assessment **either separately (`s. 41 (1)`) or jointly (`s. 41 (1A)`)**, subject to **`s. 41 (1B)`**
(separate PA is barred if the couple elects joint Salaries Tax under `s. 10 (3)`) and **`s. 29 (1) (b) (i) (B)`** (a
zero-income spouse electing separate PA precludes Married Person's Allowance on the other spouse). Because an election
may be withdrawn within 6 months (`s. 41 (3A)-(3C)`), rational taxpayers elect the valid regime that minimises total
household tax (`optimalTotal ≤ schedularTotal`). Any Parts 2, 3 and 4 taxes charged on income included in Personal
Assessment are set off and refunded to the extent of the excess (`s. 43 (2), (3)`).
-/

namespace CnhkGlobal.PersonalAssessment
open TaxKernel TaxKernel.Global Lean

/-- Select the year of assessment's statutory parameter record from `m.year` (`≥ 2026` -> `2026/27`, otherwise `2025/26`). -/
def paramsOf (m : GlobalModel) : Salaries.Params :=
  if m.year ≥ 2026 then Y2026.p26 else Salaries.p25

/-! ## Part 4 self-employed mandatory MPF (`s. 16AA`, `Sch. 3B`, `Cap. 485 s. 7C`) & unincorporated Profits Tax -/

/-- Mandatory employee retirement deduction allowable under Part 4A (`s. 26G`, `Sch. 3B`), used to reduce the remaining
`s. 16AA (2) (b)` self-employed ceiling so the combined mandatory MPF deduction never exceeds `Sch. 3B` ($18,000). -/
def empMpfAllowable (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  if Salaries.assessableIncome p c i a > 0 then
    min (pos (Salaries.employeeRetirementDeductionBase p c i a)) (pos p.mpfMax)
  else 0

/-- Optional supplied record of actual mandatory self-employed MPF payments in the assessment year. -/
def actualMpfSelfEmployedPaid (p : Salaries.Params) (c : HouseholdLine) (i : Nat) : Option Int :=
  let r := Salaries.jget (Salaries.adultRaw c i) "mandatoryMpfSelfEmployedPayments"
  match (Salaries.jget r "amountPaid").getNat? with
  | .ok paid => if Salaries.jstr (Salaries.jget r "yearOfAssessment") == p.ya then some (Int.ofNat paid) else none
  | _ => none

/-- Self-employed mandatory MPF contribution paid (`Cap. 485 s. 7C`, `Sch. 2 item 3` $85,200/yr, `Sch. 3 item 3`
$360,000/yr, 5 % for ages 18 to below 65 when no explicit payment record is supplied). -/
def seMpfPaid (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  (actualMpfSelfEmployedPaid p c i).getD (Salaries.mpfMandatory a.age a.selfEmployment)

/-- Allowable `s. 16AA (1)-(2)` deduction against Part 4 unincorporated business profits: capped at `Sch. 3B` ($18,000)
less any `s. 26G` employee deduction (`s. 16AA (2) (b)`), and never exceeding the positive business profit. -/
def seMpfDeduction (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  let emp := empMpfAllowable p c i a
  let remCap := pos (pos p.mpfMax - emp)
  min (pos a.selfEmployment) (min (pos (seMpfPaid p c i a)) remCap)

-- provenance: property (statutory invariant of IRO s. 16AA (2) (b) & Sch. 3B: combined s. 26G + s. 16AA <= mpfMax)
/-- Combined employee (`s. 26G`) and self-employed (`s. 16AA`) mandatory MPF deductions never exceed `p.mpfMax`. -/
theorem mpf_combined_le_max (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) :
    empMpfAllowable p c i a + seMpfDeduction p c i a ≤ pos p.mpfMax := by
  unfold seMpfDeduction empMpfAllowable
  split <;> simp only [pos] <;> omega

/-- Part 4 assessable profits of an unincorporated business (`s. 14`, after `s. 16AA` mandatory MPF). -/
def assessableProfits (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  pos a.selfEmployment - seMpfDeduction p c i a

/-- Part 4 schedular unincorporated business Profits Tax charge (`s. 14 (2) (b)`, `Schedule 8A s. 2`: 7.5 % on the first
$2,000,000, 15 % above; reduced in 2025/26 by up to $3,000 under `s. 100 (2)` and `Schedule 43 item 2`). -/
def unincorporatedProfitsCharge (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Option Charge :=
  let grossSe := pos a.selfEmployment
  if grossSe ≤ 0 then none else
  let ded := seMpfDeduction p c i a
  let prof := pos (grossSe - ded)
  let taxGross := Corporate.sch8A.tax {} prof
  let cut := if p.cutMax > 0 then min (taxGross * p.cutBp / BP) p.cutMax else 0
  let st := "IRO (Cap. 112) s. 14 (2) (b), s. 16AA, Sch. 3B, Schedule 8A s. 2: 7.5 % on the first HKD 2,000,000, 15 % above"
    ++ (if p.cutMax > 0 then "; s. 100 (2), Sch. 43 (2025/26): reduced by the lesser of 100 % and $3,000 (Ord. 2 of 2026)" else "")
  some (charge .pit "Profits tax (unincorporated business)" grossSe (fun _ => prof)
    (fun _ => taxGross) (credit := cut) (event := s!"adult {i + 1}") (statute := st))

-- provenance: property (master equation well-formedness of unincorporated Profits Tax charges)
theorem unincorporatedProfitsCharge_wf (p : Salaries.Params) (c : HouseholdLine) (i : Nat) (a : Adult) (ch : Charge)
    (h : unincorporatedProfitsCharge p c i a = some ch) : ch.WF := by
  dsimp only [unincorporatedProfitsCharge] at h
  by_cases hse : pos a.selfEmployment ≤ 0
  · simp [hse] at h
  · simp only [hse, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact charge_wf ..

/-! ## Part 7 Personal Assessment core engine (`ss. 41, 42, 42A, 43, 100 (4)-(5)`) -/

/-- One individual's statutory inputs for Part 3 Salaries Tax, Part 2/4 Schedular Taxes, and Part 7 Personal Assessment. -/
structure PersonPA where
  age : Nat := 40
  /-- Part 3 assessable income before s. 12 (1) (e) self-education (`s. 8 (1)` less `s. 8 (2) (cb)`) -/
  salariesAssessable : Int := 0
  /-- Part 3 s. 12 (1) (e) self-education expenses (already capped at $100,000 and `salariesAssessable`) -/
  selfEd : Int := 0
  /-- Part 2 net assessable value (`80 %` of net rent after rates/irrecoverable rent, `ss. 5 (1A), 5B`, `s. 42 (1) (a)`) -/
  rentalNav : Int := 0
  /-- Borrowing interest incurred to produce `rentalNav` (`s. 42 (1)` proviso; capped at `rentalNav`) -/
  rentalInterest : Int := 0
  /-- Part 4 assessable profits of unincorporated business (`s. 14`, after `s. 16AA` self-employed MPF) -/
  assessableProfits : Int := 0
  /-- Part 4 current-year business loss (`s. 42 (2) (b)`), where `selfEmployment < 0` -/
  currentBusinessLoss : Int := 0
  /-- Brought-forward Personal Assessment loss (`s. 42 (5), (6)`) -/
  lossBroughtForward : Int := 0
  /-- Part 4A deductions other than charitable donations (already capped per head: `s. 26G`, `26O/26S`, `26K`, `26E`, `26Y`, `26D`) -/
  part4aOther : Int := 0
  /-- Raw qualifying charitable donations (`≥ $100` threshold already checked, `s. 26C (1)`) -/
  donations : Int := 0
  /-- Individual Part 5 allowances other than basic/married/child/singleParent (`ss. 28A, 30, 30A, 30B, 31A`) -/
  ownAllowances : Int := 0
  /-- Single parent allowance when unmarried (`s. 32`) -/
  singleParent : Int := 0
  /-- Schedular Part 2 Property Tax due on this person's properties -/
  schedularPropertyDue : Int := 0
  /-- Schedular Part 4 Unincorporated Profits Tax due on this person's business (after `s. 100 (2)` reduction) -/
  schedularProfitsDue : Int := 0
  deriving Repr, Inhabited

/-- Whether the individual has any income assessable under the Ordinance (`s. 41 (1A) (b)`, `s. 29 (1) (b) (i) (A)`). -/
def PersonPA.hasAssessableIncome (x : PersonPA) : Bool :=
  x.rentalNav > 0 || x.salariesAssessable > 0 || x.assessableProfits > 0

/-- Eligibility to make a Personal Assessment election (`s. 41 (1) (a)`: age 18 or above). -/
def PersonPA.eligible (x : PersonPA) : Bool := x.age ≥ 18

/-- Net assessable income under Part 3 (`s. 12 (1)`, `s. 42 (1) (b)`). -/
def PersonPA.salariesNetAssessable (x : PersonPA) : Int :=
  pos (pos x.salariesAssessable - min (pos x.salariesAssessable) (pos x.selfEd))

/-- Rental net assessable value after `s. 42 (1)` proviso mortgage interest (interest capped at `rentalNav`). -/
def PersonPA.rentalNetForPA (x : PersonPA) : Int :=
  pos (pos x.rentalNav - min (pos x.rentalNav) (pos x.rentalInterest))

/-- Total income of an individual under `s. 42 (1) (a)-(c)`. -/
def PersonPA.totalIncome (x : PersonPA) : Int :=
  x.rentalNetForPA + x.salariesNetAssessable + pos x.assessableProfits

/-- Total Part 4 loss available under `s. 42 (2) (b)` and `s. 42 (5)`. -/
def PersonPA.totalLoss (x : PersonPA) : Int :=
  pos x.currentBusinessLoss + pos x.lossBroughtForward

/-- Detailed result of one Part 7 Personal Assessment (individual `s. 41 (1)` or joint married `s. 41 (1A)`). -/
structure PAAssessed where
  who : String
  totalIncome : Int
  part4aDeductions : Int
  lossSetOff : Int
  lossCarryForward : Int
  reducedTotalIncome : Int
  allowances : Int
  nci : Int
  progressive : Int
  standard : Int
  gross : Int
  cut : Int
  due : Int
  /-- Pro-rata tax apportioned to adult 1 (`s. 43 (2B)`, `s. 100 (5)`) -/
  spouse1Due : Int
  /-- Pro-rata tax apportioned to adult 2 (`s. 43 (2B)`, `s. 100 (5)`) -/
  spouse2Due : Int
  deriving Repr, Inhabited

/-- Pro-rata apportionment of joint Personal Assessment tax between spouses (`s. 43 (2B)`, `s. 100 (5)`), rounded to
nearest dollar as in IRD `example2627.pdf` Example 5 (`18,040 * 371,000 / 551,000 = 12,147`, remainder `5,893`;
`15,040 * 371,000 / 551,000 = 10,127`, remainder `4,913`). -/
def apportionJoint (due rti1 rti2 : Int) : Int × Int :=
  let tot := pos rti1 + pos rti2
  if tot ≤ 0 then (due, 0)
  else
    let s1 := divR .halfUp (due * pos rti1) tot
    (s1, due - s1)

-- provenance: property (exactness of s. 43 (2B) & s. 100 (5) spousal apportionment)
/-- The apportioned spousal shares of a joint Personal Assessment always sum exactly to total `due`. -/
theorem apportionJoint_sum (due rti1 rti2 : Int) :
    (apportionJoint due rti1 rti2).1 + (apportionJoint due rti1 rti2).2 = due := by
  dsimp only [apportionJoint]
  by_cases h : pos rti1 + pos rti2 ≤ 0 <;> simp [h] <;> omega

/-- Individual Personal Assessment under `s. 41 (1)`, `s. 42 (1)-(2)`, `s. 42A (1) (a)`, `s. 43 (1), (1A)`, `s. 100 (4)`. -/
def assessSinglePA (p : Salaries.Params) (who : String) (x : PersonPA) (extraAllow : Int) : PAAssessed :=
  let ti := x.totalIncome
  let loss := x.totalLoss
  -- s. 26C (2) (b) (iii) (A) & (C): 35 % of (total income after loss + s. 12 (1) (e) self-education)
  let donCap := pos (ti - loss + min (pos x.salariesAssessable) (pos x.selfEd)) * pos p.donationBp / BP
  let don := min (pos x.donations) donCap
  let p4a := pos x.part4aOther + don
  let rti := pos (ti - p4a - loss)
  -- s. 42 (5) (a) (i), (b) (i): excess up to the Part 4 loss carries forward; excess Part 4A deductions do not (s. 42 (5) (c) (i))
  let excess := pos (p4a + loss - ti)
  let cfw := min excess loss
  let allow := pos extraAllow + pos x.ownAllowances
  let nci := pos (rti - allow)
  let prog := p.bands.tax {} nci
  let std := p.standard.tax {} rti
  let g := min prog std
  let cut := if p.cutMax > 0 then min (g * p.cutBp / BP) p.cutMax else 0
  let due := g - cut
  { who, totalIncome := ti, part4aDeductions := min ti p4a, lossSetOff := min (pos (ti - p4a)) loss,
    lossCarryForward := cfw, reducedTotalIncome := rti, allowances := allow, nci, progressive := prog,
    standard := std, gross := g, cut, due, spouse1Due := due, spouse2Due := 0 }

/-- Inter-spouse excess set-off identity (`s. 42 (5) (a) (ii), (b) (ii), (c) (ii)`, `s. 42 (10)`, `s. 42A (1) (b)`):
compute each spouse's reduced total income after cross-spouse set-off of excess deductions and losses. -/
def spouseReducedIncomes (ti1 r1 ti2 r2 : Int) : Int × Int :=
  let base1 := pos (pos ti1 - pos r1)
  let ex1 := pos (pos r1 - pos ti1)
  let base2 := pos (pos ti2 - pos r2)
  let ex2 := pos (pos r2 - pos ti2)
  (pos (base1 - ex2), pos (base2 - ex1))

-- provenance: property (s. 42 (10) & s. 42A (1) (b) separate reduction + cross-spouse excess set-off equals aggregate net)
/-- Separate spousal reduction with `s. 42 (5)` cross-spouse excess set-off always sums to `pos ((ti1 + ti2) - (r1 + r2))`. -/
theorem spouseReducedIncomes_sum (ti1 r1 ti2 r2 : Int) :
    (spouseReducedIncomes ti1 r1 ti2 r2).1 + (spouseReducedIncomes ti1 r1 ti2 r2).2
      = pos (pos ti1 + pos ti2 - (pos r1 + pos r2)) := by
  dsimp only [spouseReducedIncomes]
  simp only [pos]
  omega

/-- Joint Married Personal Assessment under `s. 41 (1A)` (or `s. 41 (1)` + `s. 29 (1) (b) (i)` + `s. 42 (6)`),
`s. 42 (10)`, `s. 42A (1) (b)`, `s. 43 (1) (b), (1A), (2B)`, `s. 100 (4), (5)`. -/
def assessJointPA (p : Salaries.Params) (who : String) (x1 x2 : PersonPA)
    (jointOtherP4A jointDonations jointExtraAllow : Int) : PAAssessed :=
  let ti1 := x1.totalIncome
  let ti2 := x2.totalIncome
  let l1 := x1.totalLoss
  let l2 := x2.totalLoss
  let ed1 := min (pos x1.salariesAssessable) (pos x1.selfEd)
  let ed2 := min (pos x2.salariesAssessable) (pos x2.selfEd)
  -- Aggregate 35 % charitable donation cap across aggregated total income (s. 26C (2) (b) (iii))
  let donCap := pos (ti1 + ti2 - (l1 + l2) + ed1 + ed2) * pos p.donationBp / BP
  let don := min (pos (x1.donations + x2.donations + jointDonations)) donCap
  -- Allocate shared household deductions (`jointOtherP4A + don`) across spouses in proportion / up to remaining income
  let shared := pos jointOtherP4A + don
  let rem1 := pos (ti1 - pos x1.part4aOther - l1)
  let sh1 := min shared rem1
  let sh2 := shared - sh1
  let r1 := pos x1.part4aOther + sh1 + l1
  let r2 := pos x2.part4aOther + sh2 + l2
  let (rti1, rti2) := spouseReducedIncomes ti1 r1 ti2 r2
  let rti := rti1 + rti2
  let p4aTot := pos x1.part4aOther + pos x2.part4aOther + shared
  let lossTot := l1 + l2
  let excess := pos (p4aTot + lossTot - (ti1 + ti2))
  let cfw := min excess lossTot
  let allow := pos jointExtraAllow + pos x1.ownAllowances + pos x2.ownAllowances
  let nci := pos (rti - allow)
  let prog := p.bands.tax {} nci
  let std := p.standard.tax {} rti
  let g := min prog std
  let cut := if p.cutMax > 0 then min (g * p.cutBp / BP) p.cutMax else 0
  let due := g - cut
  let (s1, s2) := apportionJoint due rti1 rti2
  { who, totalIncome := ti1 + ti2, part4aDeductions := min (ti1 + ti2) p4aTot,
    lossSetOff := min (pos (ti1 + ti2 - p4aTot)) lossTot, lossCarryForward := cfw,
    reducedTotalIncome := rti, allowances := allow, nci, progressive := prog,
    standard := std, gross := g, cut, due, spouse1Due := s1, spouse2Due := s2 }

/-- Separate Part 3 Salaries Tax on one person when Personal Assessment is evaluated per spouse (`s. 10 (1)`, `s. 12B`). -/
def separateSalariesDue (p : Salaries.Params) (x : PersonPA) (allow : Int) : Int :=
  if x.salariesAssessable ≤ 0 then 0 else
  let donCap := pos x.salariesAssessable * pos p.donationBp / BP
  let ded := min (pos x.salariesAssessable) (pos x.selfEd) + pos x.part4aOther + min (pos x.donations) donCap
  (Salaries.assess p "sep" x.salariesAssessable ded allow).due

/-- Complete election mode selected by the rational taxpayer / married couple. -/
inductive ElectionMode where
  | schedular
  | singlePA
  | marriedJointPA
  | marriedSepPA1
  | marriedSepPA2
  | marriedSepPABoth
  | unmarriedPA1
  | unmarriedPA2
  | unmarriedPABoth
  deriving Repr, DecidableEq, Inhabited

structure Decision where
  mode : ElectionMode
  schedularTotal : Int
  optimalTotal : Int
  paAssessments : List PAAssessed
  /-- Remaining schedular tax payable by any adult not included in `paAssessments` -/
  nonPaRemainingTax : Int
  deriving Repr, Inhabited

/-- Pick the better of two candidate `Decision`s, keeping `best` on ties so Personal Assessment is only elected when it
strictly reduces total tax (`cand.optimalTotal < best.optimalTotal`). -/
def pickBetter (best cand : Decision) : Decision :=
  if cand.optimalTotal < best.optimalTotal then cand else best

-- provenance: property (monotonicity of rational election choice)
theorem pickBetter_le_left (a b : Decision) : (pickBetter a b).optimalTotal ≤ a.optimalTotal := by
  unfold pickBetter; split <;> omega

-- provenance: property (monotonicity of rational election choice)
theorem pickBetter_le_right (a b : Decision) : (pickBetter a b).optimalTotal ≤ b.optimalTotal := by
  unfold pickBetter; split <;> omega

/-- Evaluate the complete Part 7 Personal Assessment election space on structured household inputs.
* `married`: spouses not living apart (`c.married`).
* `x2?`: whether `adult 2` exists (`some x2`).
* `kidsAllow`: total child + disabled-child allowance (`s. 31 (3)`: must be claimed by one spouse).
* `disabledSpouse1`, `disabledSpouse2`: `s. 31A (4) (a)` dependent disabled spouse allowance when married person's allowance applies. -/
def decideStructured (p : Salaries.Params) (married : Bool) (x1 : PersonPA) (x2? : Option PersonPA)
    (kidsAllow disabledSpouse1 disabledSpouse2 : Int) (bookedSchedular : Int) : Decision :=
  let base : Decision :=
    { mode := .schedular, schedularTotal := bookedSchedular, optimalTotal := bookedSchedular,
      paAssessments := [], nonPaRemainingTax := bookedSchedular }
  match x2? with
  | none =>
    if !x1.eligible || (!x1.hasAssessableIncome && x1.totalLoss == 0) then base else
    let pa := assessSinglePA p "adult 1 (personal assessment)" x1 (p.basic + kidsAllow + x1.singleParent)
    let cand : Decision :=
      { mode := .singlePA, schedularTotal := bookedSchedular, optimalTotal := pa.due,
        paAssessments := [pa], nonPaRemainingTax := 0 }
    pickBetter base cand
  | some x2 =>
    if married then
      -- 1. Joint PA under s. 41 (1A) (both have assessable income and at least one eligible),
      --    or single-earner s. 41 (1) with s. 29 (1) (b) (i) Married Person's Allowance (and s. 42 (6) spouse loss carryforward)
      let dJoint : Decision :=
        if x1.hasAssessableIncome && x2.hasAssessableIncome then
          if !(x1.eligible || x2.eligible) then base else
          let pa := assessJointPA p "adults 1 and 2 (joint personal assessment)" x1 x2 0 0 (p.married + kidsAllow)
          { mode := .marriedJointPA, schedularTotal := bookedSchedular, optimalTotal := pa.due,
            paAssessments := [pa], nonPaRemainingTax := 0 }
        else if x1.hasAssessableIncome && !x2.hasAssessableIncome then
          if !x1.eligible then base else
          let pa := assessJointPA p "adult 1 (personal assessment)" x1 x2 0 0 (p.married + kidsAllow + disabledSpouse2)
          { mode := .marriedJointPA, schedularTotal := bookedSchedular, optimalTotal := pa.due,
            paAssessments := [pa], nonPaRemainingTax := 0 }
        else if !x1.hasAssessableIncome && x2.hasAssessableIncome then
          if !x2.eligible then base else
          let pa := assessJointPA p "adult 2 (personal assessment)" x1 x2 0 0 (p.married + kidsAllow + disabledSpouse1)
          { mode := .marriedJointPA, schedularTotal := bookedSchedular, optimalTotal := pa.due,
            paAssessments := [pa], nonPaRemainingTax := 0 }
        else base
      -- 2. Separate PA for Adult 1 (s. 41 (1)), Separate Schedular for Adult 2 (s. 41 (1B) forbids joint Salaries s. 10 (3);
      --    s. 29 (1) (b) (i) (B) restricts Adult 2 to p.basic even if Adult 1 had zero salaries income!)
      let dSep1 : Decision :=
        if !x1.eligible || !x1.hasAssessableIncome then base else
        let a1Base := if !x2.hasAssessableIncome then p.married + disabledSpouse2 else p.basic
        let pa1_k1 := assessSinglePA p "adult 1 (personal assessment)" x1 (a1Base + kidsAllow)
        let rem2_k1 := separateSalariesDue p x2 (p.basic + x2.ownAllowances) + x2.schedularPropertyDue + x2.schedularProfitsDue
        let pa1_k2 := assessSinglePA p "adult 1 (personal assessment)" x1 a1Base
        let rem2_k2 := separateSalariesDue p x2 (p.basic + kidsAllow + x2.ownAllowances) + x2.schedularPropertyDue + x2.schedularProfitsDue
        if pa1_k2.due + rem2_k2 < pa1_k1.due + rem2_k1 then
          { mode := .marriedSepPA1, schedularTotal := bookedSchedular, optimalTotal := pa1_k2.due + rem2_k2,
            paAssessments := [pa1_k2], nonPaRemainingTax := rem2_k2 }
        else
          { mode := .marriedSepPA1, schedularTotal := bookedSchedular, optimalTotal := pa1_k1.due + rem2_k1,
            paAssessments := [pa1_k1], nonPaRemainingTax := rem2_k1 }
      -- 3. Separate PA for Adult 2 (s. 41 (1)), Separate Schedular for Adult 1
      let dSep2 : Decision :=
        if !x2.eligible || !x2.hasAssessableIncome then base else
        let a2Base := if !x1.hasAssessableIncome then p.married + disabledSpouse1 else p.basic
        let pa2_k1 := assessSinglePA p "adult 2 (personal assessment)" x2 a2Base
        let rem1_k1 := separateSalariesDue p x1 (p.basic + kidsAllow + x1.ownAllowances) + x1.schedularPropertyDue + x1.schedularProfitsDue
        let pa2_k2 := assessSinglePA p "adult 2 (personal assessment)" x2 (a2Base + kidsAllow)
        let rem1_k2 := separateSalariesDue p x1 (p.basic + x1.ownAllowances) + x1.schedularPropertyDue + x1.schedularProfitsDue
        if pa2_k2.due + rem1_k2 < pa2_k1.due + rem1_k1 then
          { mode := .marriedSepPA2, schedularTotal := bookedSchedular, optimalTotal := pa2_k2.due + rem1_k2,
            paAssessments := [pa2_k2], nonPaRemainingTax := rem1_k2 }
        else
          { mode := .marriedSepPA2, schedularTotal := bookedSchedular, optimalTotal := pa2_k1.due + rem1_k1,
            paAssessments := [pa2_k1], nonPaRemainingTax := rem1_k1 }
      -- 4. Both Adult 1 and Adult 2 elect Separate PA (s. 41 (1) each)
      let dSepBoth : Decision :=
        if !x1.eligible || !x2.eligible || !x1.hasAssessableIncome || !x2.hasAssessableIncome then base else
        let p1_k1 := assessSinglePA p "adult 1 (personal assessment)" x1 (p.basic + kidsAllow)
        let p2_k1 := assessSinglePA p "adult 2 (personal assessment)" x2 p.basic
        let p1_k2 := assessSinglePA p "adult 1 (personal assessment)" x1 p.basic
        let p2_k2 := assessSinglePA p "adult 2 (personal assessment)" x2 (p.basic + kidsAllow)
        if p1_k2.due + p2_k2.due < p1_k1.due + p2_k1.due then
          { mode := .marriedSepPABoth, schedularTotal := bookedSchedular, optimalTotal := p1_k2.due + p2_k2.due,
            paAssessments := [p1_k2, p2_k2], nonPaRemainingTax := 0 }
        else
          { mode := .marriedSepPABoth, schedularTotal := bookedSchedular, optimalTotal := p1_k1.due + p2_k1.due,
            paAssessments := [p1_k1, p2_k1], nonPaRemainingTax := 0 }
      pickBetter (pickBetter (pickBetter (pickBetter base dJoint) dSep1) dSep2) dSepBoth
    else
      -- Unmarried 2-adult household: each adult may independently elect s. 41 (1) Personal Assessment
      let dU1 : Decision :=
        if !x1.eligible || !x1.hasAssessableIncome then base else
        let p1_k1 := assessSinglePA p "adult 1 (personal assessment)" x1 (p.basic + kidsAllow + x1.singleParent)
        let r2_k1 := separateSalariesDue p x2 (p.basic + x2.ownAllowances) + x2.schedularPropertyDue + x2.schedularProfitsDue
        let p1_k2 := assessSinglePA p "adult 1 (personal assessment)" x1 p.basic
        let r2_k2 := separateSalariesDue p x2 (p.basic + kidsAllow + x2.singleParent + x2.ownAllowances) + x2.schedularPropertyDue + x2.schedularProfitsDue
        if p1_k2.due + r2_k2 < p1_k1.due + r2_k1 then
          { mode := .unmarriedPA1, schedularTotal := bookedSchedular, optimalTotal := p1_k2.due + r2_k2,
            paAssessments := [p1_k2], nonPaRemainingTax := r2_k2 }
        else
          { mode := .unmarriedPA1, schedularTotal := bookedSchedular, optimalTotal := p1_k1.due + r2_k1,
            paAssessments := [p1_k1], nonPaRemainingTax := r2_k1 }
      let dU2 : Decision :=
        if !x2.eligible || !x2.hasAssessableIncome then base else
        let p2_k1 := assessSinglePA p "adult 2 (personal assessment)" x2 p.basic
        let r1_k1 := separateSalariesDue p x1 (p.basic + kidsAllow + x1.singleParent + x1.ownAllowances) + x1.schedularPropertyDue + x1.schedularProfitsDue
        let p2_k2 := assessSinglePA p "adult 2 (personal assessment)" x2 (p.basic + kidsAllow + x2.singleParent)
        let r1_k2 := separateSalariesDue p x1 (p.basic + x1.ownAllowances) + x1.schedularPropertyDue + x1.schedularProfitsDue
        if p2_k2.due + r1_k2 < p2_k1.due + r1_k1 then
          { mode := .unmarriedPA2, schedularTotal := bookedSchedular, optimalTotal := p2_k2.due + r1_k2,
            paAssessments := [p2_k2], nonPaRemainingTax := r1_k2 }
        else
          { mode := .unmarriedPA2, schedularTotal := bookedSchedular, optimalTotal := p2_k1.due + r1_k1,
            paAssessments := [p2_k1], nonPaRemainingTax := r1_k1 }
      let dUBoth : Decision :=
        if !x1.eligible || !x2.eligible || !x1.hasAssessableIncome || !x2.hasAssessableIncome then base else
        let p1_k1 := assessSinglePA p "adult 1 (personal assessment)" x1 (p.basic + kidsAllow + x1.singleParent)
        let p2_k1 := assessSinglePA p "adult 2 (personal assessment)" x2 p.basic
        let p1_k2 := assessSinglePA p "adult 1 (personal assessment)" x1 p.basic
        let p2_k2 := assessSinglePA p "adult 2 (personal assessment)" x2 (p.basic + kidsAllow + x2.singleParent)
        if p1_k2.due + p2_k2.due < p1_k1.due + p2_k1.due then
          { mode := .unmarriedPABoth, schedularTotal := bookedSchedular, optimalTotal := p1_k2.due + p2_k2.due,
            paAssessments := [p1_k2, p2_k2], nonPaRemainingTax := 0 }
        else
          { mode := .unmarriedPABoth, schedularTotal := bookedSchedular, optimalTotal := p1_k1.due + p2_k1.due,
            paAssessments := [p1_k1, p2_k1], nonPaRemainingTax := 0 }
      pickBetter (pickBetter (pickBetter base dU1) dU2) dUBoth

-- provenance: property (core optimality guarantee of rational Part 7 Personal Assessment election)
/-- **Optimality theorem**: for every parameter year, household structure and schedular baseline, rational Personal
Assessment election never exceeds the schedular tax (`optimalTotal ≤ bookedSchedular`). -/
theorem decideStructured_optimal_le_schedular (p : Salaries.Params) (married : Bool) (x1 : PersonPA)
    (x2? : Option PersonPA) (kids d1 d2 bookedSchedular : Int) :
    (decideStructured p married x1 x2? kids d1 d2 bookedSchedular).optimalTotal ≤ bookedSchedular := by
  unfold decideStructured
  cases x2? with
  | none =>
    dsimp only
    split
    · exact Int.le_refl _
    · exact pickBetter_le_left _ _
  | some x2 =>
    dsimp only
    split
    · exact Int.le_trans (pickBetter_le_left _ _)
        (Int.le_trans (pickBetter_le_left _ _)
          (Int.le_trans (pickBetter_le_left _ _) (pickBetter_le_left _ _)))
    · exact Int.le_trans (pickBetter_le_left _ _)
        (Int.le_trans (pickBetter_le_left _ _) (pickBetter_le_left _ _))

-- provenance: property (optimality against single-person Part 7 Personal Assessment when eligible)
/-- For an eligible single taxpayer with assessable income, `decideStructured` achieves at most the Part 7 PA tax. -/
theorem decideStructured_single_le_pa (p : Salaries.Params) (married : Bool) (x1 : PersonPA)
    (kids d1 d2 bookedSchedular : Int)
    (hElig : x1.eligible = true) (hInc : x1.hasAssessableIncome = true) :
    (decideStructured p married x1 none kids d1 d2 bookedSchedular).optimalTotal
      ≤ (assessSinglePA p "adult 1 (personal assessment)" x1 (p.basic + kids + x1.singleParent)).due := by
  unfold decideStructured
  have hCond : (!x1.eligible || (!x1.hasAssessableIncome && x1.totalLoss == 0)) = false := by
    simp [hElig, hInc]
  simp only [hCond, Bool.false_eq_true, ↓reduceIte]
  exact pickBetter_le_right _ _

/-! ## Extraction from `CanonGlobal` & Charge Booking (`s. 43 (2), (3)`) -/

/-- Read borrowing interest on let property (`rentalLoanInterest`, or declared alias `inLetPropertyBorrowingInterest`). -/
def readRentalLoanInterest (j : Json) : Int :=
  pos (Salaries.jnum2 j "rentalLoanInterest" "inLetPropertyBorrowingInterest")

/-- Read brought-forward Personal Assessment loss (`personalAssessmentLossBroughtForward`, or declared alias `lossBroughtForward`). -/
def readPaLossBroughtForward (j : Json) : Int :=
  pos (Salaries.jnum2 j "personalAssessmentLossBroughtForward" "lossBroughtForward")

/-- Household-level rental NAV (`80 %` of `household.rentalIncome`), schedular Property Tax, and rental loan interest
apportioned between adult 0 and adult 1 (`s. 42 (1) (a)` proviso: explicit `rentalOwnerAdult`, `rentalShareAdult1Bp`, or
equal joint-owner split). -/
def householdRentSplit (c : HouseholdLine) : (Int × Int × Int) × (Int × Int × Int) :=
  let r := pos c.rentalIncome
  if r ≤ 0 then ((0, 0, 0), (0, 0, 0)) else
  let hhLoan := readRentalLoanInterest c.raw
  let propTax (rent : Int) : Int := divR .down (1500 * divR .down (8000 * pos rent) BP) BP
  if c.adults.length < 2 then
    let nav := divR .down (8000 * r) BP
    ((nav, min nav hhLoan, propTax r), (0, 0, 0))
  else
    let ownerOpt : Option Nat :=
      match Salaries.jget c.raw "rentalOwnerAdult" with
      | .num n =>
        let v := numToInt n
        if Json.num n == toJson v && (v == 0 || v == 1) then some v.toNat else none
      | _ => none
    match ownerOpt with
    | some 0 =>
      let nav := divR .down (8000 * r) BP
      ((nav, min nav hhLoan, propTax r), (0, 0, 0))
    | some _ =>
      let nav := divR .down (8000 * r) BP
      ((0, 0, 0), (nav, min nav hhLoan, propTax r))
    | none =>
      let totalTax := propTax r
      let nav := divR .down (8000 * r) BP
      match (Salaries.jget c.raw "rentalShareAdult1Bp").getNat? with
      | .ok bp1 =>
        let b := min 10000 (Int.ofNat bp1)
        let nav1 := divR .down (nav * b) BP
        let nav2 := nav - nav1
        let l1 := min nav1 (divR .down (hhLoan * b) BP)
        let l2 := min nav2 (hhLoan - divR .down (hhLoan * b) BP)
        let t1 := divR .down (totalTax * b) BP
        ((nav1, l1, t1), (nav2, l2, totalTax - t1))
      | .error _ =>
        let nav1 := half1 nav
        let nav2 := half2 nav
        let t1 := half1 totalTax
        ((nav1, min nav1 (half1 hhLoan), t1), (nav2, min nav2 (half2 hhLoan), totalTax - t1))

/-- Sum of `incomes` domestic `.rent` items (`Capital.fam0`) belonging to `person == idx`: `(nav, loanInt, propTax)`. -/
def incomesRentFor (g : CanonGlobal) (idx : Nat) : Int × Int × Int :=
  g.incomes.zipIdx.foldl (fun (accNav, accInt, accTax) (inc, k) =>
    if inc.kind == .rent && !inc.foreign && inc.person == idx then
      let netRent := Capital.rentAfterRates g k inc.amount
      let nav := divR .down (8000 * netRent) BP
      let rInt := readRentalLoanInterest (Capital.rentRaw g k)
      let tax := divR .down (1200 * netRent) BP
      (accNav + nav, accInt + min nav rInt, accTax + tax)
    else (accNav, accInt, accTax)) (0, 0, 0)

/-- Build `PersonPA` records for the household's adults from `g : CanonGlobal`. -/
def extractPersons (p : Salaries.Params) (g : CanonGlobal) : PersonPA × Option PersonPA :=
  let c := g.household
  let a1 : Adult := c.adults.headD {}
  let ((hhNav1, hhInt1, hhTax1), (hhNav2, hhInt2, hhTax2)) := householdRentSplit c
  let (incNav1, incInt1, incTax1) := incomesRentFor g 0
  let (incNav2, incInt2, incTax2) := incomesRentFor g 1
  let resCap := Salaries.residenceCeiling p c
  let gifts := if pos c.charitable ≥ p.donationMin then pos c.charitable else 0
  let pc := pos c.pensionContributions + Salaries.qdapHousehold c
  let hliHh := Salaries.homeLoanInterestHousehold p c
  let drHh := Salaries.domesticRentsHousehold p c
  let vhisHh := Salaries.vhisHousehold c
  let mkOne (idx : Nat) (a : Adult) (rNav rInt rTax shQdap shGift shHli shDr shVhis extraCare extraOwnAllow : Int) : PersonPA :=
    let salAss := Salaries.assessableIncome p c idx a
    let ed := min salAss (Salaries.selfEducationDeduction c idx)
    let prof := assessableProfits p c idx a
    let profTax := match unincorporatedProfitsCharge p c idx a with | some ch => ch.due | none => 0
    let curLoss := if a.selfEmployment < 0 then -a.selfEmployment else 0
    let bfw := readPaLossBroughtForward (Salaries.adultRaw c idx)
    let ownRentInt := readRentalLoanInterest (Salaries.adultRaw c idx)
    let totNav := rNav
    let totRentInt := min totNav (rInt + ownRentInt)
    let empMpf := empMpfAllowable p c idx a
    let qdap := min (shQdap + Salaries.qdapTvcAdultOwn c idx) p.tvcMax
    let hli := min (shHli + Salaries.homeLoanInterestAdult p c idx) resCap
    let dr := min (shDr + Salaries.domesticRentsAdult p c idx) resCap
    let vh := shVhis + Salaries.vhisAdult c idx
    let care := Salaries.directElderlyCareAdult p c idx + extraCare
    let ownGifts := shGift + (if pos (Salaries.jnum (Salaries.jget (Salaries.adultRaw c idx) "charitable")) ≥ p.donationMin then
      pos (Salaries.jnum (Salaries.jget (Salaries.adultRaw c idx) "charitable")) else 0)
    let ownAlw := Salaries.personalDisabilityAllowance p c idx + Salaries.directParentAllowanceAdult p c idx + extraOwnAllow
    let spa := Salaries.singleParentAllowance p c idx
    { age := a.age, salariesAssessable := salAss, selfEd := ed, rentalNav := totNav, rentalInterest := totRentInt,
      assessableProfits := prof, currentBusinessLoss := curLoss, lossBroughtForward := bfw,
      part4aOther := empMpf + qdap + hli + dr + vh + care, donations := ownGifts,
      ownAllowances := ownAlw, singleParent := spa,
      schedularPropertyDue := rTax, schedularProfitsDue := profTax }
  match (c.adults.drop 1).head? with
  | none =>
    let extraAllow1 := Salaries.siblingAllowance p c + Salaries.disabledSiblingAllowance p c
      + Salaries.ascendantAllowance p c + Salaries.disabledAscendantAllowance p c
    let p1 := mkOne 0 a1 (hhNav1 + incNav1) (hhInt1 + incInt1) (hhTax1 + incTax1)
      pc gifts hliHh drHh vhisHh (Salaries.elderlyCareDeduction p c) extraAllow1
    (p1, none)
  | some a2 =>
    let active1 : Bool := (hhNav1 + incNav1) > 0 || Salaries.assessableIncome p c 0 a1 > 0 || assessableProfits p c 0 a1 > 0
    let active2 : Bool := (hhNav2 + incNav2) > 0 || Salaries.assessableIncome p c 1 a2 > 0 || assessableProfits p c 1 a2 > 0
    let (t1s, t2s) := Salaries.share pc active1 active2
    let (g1s, g2s) := Salaries.share gifts active1 active2
    let (h1s, h2s) := Salaries.share hliHh active1 active2
    let (d1s, d2s) := Salaries.share drHh active1 active2
    let (v1s, v2s) := Salaries.share vhisHh active1 active2
    let p1 := mkOne 0 a1 (hhNav1 + incNav1) (hhInt1 + incInt1) (hhTax1 + incTax1) t1s g1s h1s d1s v1s 0 0
    let p2 := mkOne 1 a2 (hhNav2 + incNav2) (hhInt2 + incInt2) (hhTax2 + incTax2) t2s g2s h2s d2s v2s 0 0
    (p1, some p2)

/-- True when separated-spouse or missing-spouse scope exclusions prevent pricing Personal Assessment. -/
def paScopeExcluded (c : HouseholdLine) : Bool :=
  (c.married && c.adults.length < 2) ||
  (c.married && c.adults.zipIdx.any (fun (_, i) =>
    Salaries.jflag (Salaries.adultRaw c i) "livedApartFromSpouseThroughoutYear" == some true)) ||
  (Salaries.jflag c.raw "disablePersonalAssessment" == some true)

/-- Run the Part 7 Personal Assessment election decision on `g : CanonGlobal` against `bookedSchedular`. -/
def decideForGlobal (p : Salaries.Params) (g : CanonGlobal) (bookedSchedular : Int) : Decision :=
  if g.companyOnly || g.entity == .company || paScopeExcluded g.household then
    { mode := .schedular, schedularTotal := bookedSchedular, optimalTotal := bookedSchedular,
      paAssessments := [], nonPaRemainingTax := bookedSchedular }
  else
    let c := g.household
    let (x1, x2?) := extractPersons p g
    let kids := Salaries.childAllowance p c + Salaries.disabledChildAllowance p c
    let ds1 := Salaries.disabledSpouseAllowance p c 0
    let ds2 := Salaries.disabledSpouseAllowance p c 1
    decideStructured p c.married x1 x2? kids ds1 ds2 bookedSchedular

-- provenance: property (global optimality: Personal Assessment never increases tax on any CanonGlobal entity)
theorem decideForGlobal_optimal_le_schedular (p : Salaries.Params) (g : CanonGlobal) (bookedSchedular : Int) :
    (decideForGlobal p g bookedSchedular).optimalTotal ≤ bookedSchedular := by
  unfold decideForGlobal
  split
  · exact Int.le_refl _
  · exact decideStructured_optimal_le_schedular ..

/-- Statute citation for an elected Part 7 Personal Assessment charge. -/
def paStatute (p : Salaries.Params) (mode : ElectionMode) : String :=
  let electStr := match mode with
    | .marriedJointPA => "s. 41 (1A) (joint married election), s. 42 (10), s. 42A (1) (b), s. 43 (1) (b), (2B)"
    | _ => "s. 41 (1) (individual election), s. 42A (1) (a), s. 43 (1) (a)"
  let redStr := if p.cutMax > 0 then
    "; s. 100 (4)-(5), Sch. 43 item 3 (2025/26: 100 %, at most $3,000 per personal assessment; Ord. 2 of 2026)"
  else "; no Sch. 43 reduction for 2026/27"
  s!"IRO (Cap. 112) Part 7 ({p.ya}): {electStr}, s. 42 (1)-(2), (5), s. 43 (1A), (2), (3) (set-off and refund of Parts 2, 3 and 4 taxes), Sch. 1 (a), Sch. 2, Sch. 4{redStr}"

/-- Book the elected Part 7 Personal Assessment charge (with `s. 100 (4)` reduction and `s. 43 (2), (3)` refundable
set-off of Parts 2, 3 and 4 taxes) whenever `optimalTotal < bookedSchedular`; otherwise book nothing (`[]`). -/
def chargesFromDecision (p : Salaries.Params) (d : Decision) : List Charge :=
  if !(d.optimalTotal < d.schedularTotal) || d.paAssessments.isEmpty then [] else
  let totBase := isum (d.paAssessments.map (·.totalIncome))
  let totRelieved := isum (d.paAssessments.map fun a =>
    if a.standard < a.progressive then a.reducedTotalIncome else a.nci)
  let totGross := isum (d.paAssessments.map (·.gross))
  let totCut := isum (d.paAssessments.map (·.cut))
  -- Under s. 43 (2)-(3) & s. 100 (4): credit = s. 100 (4) reduction + net schedular tax set off on included income,
  -- so due = totGross - credit = (totGross - totCut) - (schedularTotal - nonPaRemainingTax) = optimalTotal - schedularTotal.
  let setoffCredit := totGross - (d.optimalTotal - d.schedularTotal)
  let ev := String.intercalate "; " (d.paAssessments.map (·.who))
  let _ := totCut
  [charge .pit "Personal assessment (Part 7)" totBase (fun _ => totRelieved) (fun _ => totGross)
    (credit := setoffCredit) (refundable := true) (event := ev) (statute := paStatute p d.mode)]

-- provenance: property (every Personal Assessment charge satisfies the master equation due = gross - credit)
/-- **Master equation well-formedness**: every charge emitted by `chargesFromDecision` satisfies `Charge.WF`. -/
theorem chargesFromDecision_wf (p : Salaries.Params) (d : Decision) :
    ∀ c ∈ chargesFromDecision p d, c.WF := by
  intro c hc
  unfold chargesFromDecision at hc
  split at hc
  · simp at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    exact charge_wf ..

-- provenance: property (s. 43 (2)-(3) set-off exactness: prior schedular tax + PA set-off charge = optimalTotal)
/-- **Set-off exactness**: for every decision `d`, adding `chargesFromDecision` to `d.schedularTotal` yields
`min d.optimalTotal d.schedularTotal` (and equals `d.optimalTotal` whenever `d.optimalTotal ≤ d.schedularTotal` and
`paAssessments` is non-empty when strictly better). -/
theorem chargesFromDecision_total (p : Salaries.Params) (d : Decision)
    (hValid : d.optimalTotal < d.schedularTotal → d.paAssessments ≠ []) :
    d.schedularTotal + isum ((chargesFromDecision p d).map (·.due)) = min d.optimalTotal d.schedularTotal := by
  dsimp only [chargesFromDecision]
  by_cases hlt : d.optimalTotal < d.schedularTotal
  · have hne : d.paAssessments.isEmpty = false := List.isEmpty_eq_false_iff.mpr (hValid hlt)
    simp only [hlt, decide_true, Bool.not_true, hne, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.map, isum, charge, appliedCredit]
    omega
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_or, ↓reduceIte, List.map, isum]
    omega

/-- Sum of entity-borne OECD 1100 (`pit`) schedular charges already booked before Personal Assessment. -/
def bookedPitOf (prev : List Charge) : Int :=
  isum ((prev.filter (fun c => c.oecd == .pit && c.bearer == .entity)).map (·.due))

/-- The Part 7 Personal Assessment `Family`, run after `Salaries`, `Capital.fam0`, and `MF`. -/
def family (m : GlobalModel) : Family :=
  { name := "1100 personal assessment (Part 7 election)", covers := [.pit],
    run := fun _ g prev =>
      let p := paramsOf m
      let sched := bookedPitOf prev
      chargesFromDecision p (decideForGlobal p g sched) }

-- provenance: property (every charge booked by PersonalAssessment.family satisfies Charge.WF)
theorem family_wf (m : GlobalModel) (args : List String) (g : CanonGlobal) (prev : List Charge) :
    ∀ c ∈ (family m).run args g prev, c.WF :=
  chargesFromDecision_wf _ _

/-! ## Official IRD & Statutory Verification Guards (`#guard`) -/

-- 1. Official IRD "2026-27 Budget - Tax Measures" (www.ird.gov.hk/eng/pdf/2026/example2627.pdf), Pages 7-9:
--    Example 5 (Mr. & Mrs. Chan):
--    Mr. Chan: salaries $335,000, rental income $120,000 (NAV $96,000, Property Tax $14,400), QDAP $60,000,
--              father aged 65 ($50,000 in 2025/26; $55,000 in 2026/27) & mother aged 57 ($25,000; $27,500).
--    Mrs. Chan: salaries $180,000, rental $0.
def mrChan25 : PersonPA :=
  { age := 66, salariesAssessable := 335000, rentalNav := 96000, part4aOther := 60000,
    ownAllowances := 75000, schedularPropertyDue := 14400 }
def mrsChan25 : PersonPA :=
  { age := 66, salariesAssessable := 180000 }
def p25PreBudget : Salaries.Params := { Salaries.p25 with cutBp := 0, cutMax := 0 }

-- Page 7 (Before Budget Proposals, 2025/26 without s. 100 reduction):
-- Joint PA: total income 611,000, reduced 551,000, NCI 212,000, tax 18,040, apportioned 12,147 / 5,893 (> 17,440 schedular!)
-- provenance: official-example (IRD example2627.pdf Example 5 p. 7: joint PA before budget proposals)
#guard (assessJointPA p25PreBudget "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).totalIncome == 611000
#guard (assessJointPA p25PreBudget "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).reducedTotalIncome == 551000
#guard (assessJointPA p25PreBudget "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).nci == 212000
#guard (assessJointPA p25PreBudget "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).due == 18040
#guard (assessJointPA p25PreBudget "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).spouse1Due == 12147
#guard (assessJointPA p25PreBudget "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).spouse2Due == 5893
-- Page 8 (Before Budget Proposals, Separate PA): Mr. Chan 10,960 + Mrs. Chan 960 = 11,920 (< 17,440 schedular, < 18,040 joint PA)
-- provenance: official-example (IRD example2627.pdf Example 5 pp. 8-9: separate PA election before budget proposals)
#guard (assessSinglePA p25PreBudget "mr" mrChan25 Salaries.p25.basic).nci == 164000
#guard (assessSinglePA p25PreBudget "mr" mrChan25 Salaries.p25.basic).due == 10960
#guard (decideStructured p25PreBudget true mrChan25 (some mrsChan25) 0 0 0 17440).mode == .marriedSepPA1
#guard (decideStructured p25PreBudget true mrChan25 (some mrsChan25) 0 0 0 17440).optimalTotal == 11920

-- Page 8-9 (After Budget Proposals, 2025/26 with s. 100 $3,000 cap):
-- Schedular = 0 + 0 + 14,400 = 14,400.
-- Joint PA = 18,040 - 3,000 = 15,040 (apportioned 10,127 / 4,913; disadvantageous vs 14,400!).
-- Separate PA = Mr. Chan (10,960 - 3,000 = 7,960) + Mrs. Chan 0 = 7,960!
-- provenance: official-example (IRD example2627.pdf Example 5 pp. 8-9: 2025/26 after Sch. 43 $3,000 reduction)
#guard (assessJointPA Salaries.p25 "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).due == 15040
#guard (assessJointPA Salaries.p25 "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).spouse1Due == 10127
#guard (assessJointPA Salaries.p25 "joint" mrChan25 mrsChan25 0 0 Salaries.p25.married).spouse2Due == 4913
#guard (decideStructured Salaries.p25 true mrChan25 (some mrsChan25) 0 0 0 14400).mode == .marriedSepPA1
#guard (decideStructured Salaries.p25 true mrChan25 (some mrsChan25) 0 0 0 14400).optimalTotal == 7960

-- 2026/27 (`Y2026.p26`): Mr. Chan parent allowance = 55,000 + 27,500 = 82,500; basic = 145,000; married = 290,000.
-- Schedular = 950 (Mr. Chan Salaries) + 14,400 (Property) + 700 (Mrs. Chan Salaries) = 16,050;
-- Joint PA = 12,990; Separate PA = 8,350 (Mr. Chan PA) + 700 (Mrs. Chan Salaries) = 9,050!
def mrChan26 : PersonPA := { mrChan25 with ownAllowances := 82500 }
-- provenance: official-example (IRD example2627.pdf Example 5 p. 9: 2026/27 allowances without Sch. 43 reduction)
#guard (assessJointPA Y2026.p26 "joint" mrChan26 mrsChan25 0 0 Y2026.p26.married).due == 12990
#guard (decideStructured Y2026.p26 true mrChan26 (some mrsChan25) 0 0 0 16050).mode == .marriedSepPA1
#guard (decideStructured Y2026.p26 true mrChan26 (some mrsChan25) 0 0 0 16050).optimalTotal == 9050

-- 2. Sole proprietor (`selfEmployment = 300,000`, `age = 40`):
--    s. 16AA MPF = 5 % of 300,000 = 15,000 -> assessable profits = 285,000.
--    Schedular 2026/27: 285,000 * 7.5 % = 21,375 (2025/26: 21,375 - 3,000 = 18,375).
--    PA 2026/27: 285,000 - 145,000 = 140,000 -> 4,000 + 40,000 * 10 % = 8,000 (< 21,375, elected!).
def gSole300 : CanonGlobal :=
  CanonGlobal.ofCanon { id := "sp", adults := [{ age := 40, selfEmployment := 300000 }] }
-- provenance: statute (IRO ss. 14 (2) (b), 16AA, Sch. 3B, Sch. 8A, s. 100 (2)/(4), Part 7 ss. 41-43: sole proprietor $300,000 less $15,000 mandatory MPF = $285,000)
#guard (unincorporatedProfitsCharge Y2026.p26 gSole300.household 0 { age := 40, selfEmployment := 300000 }).map (·.due) == some 21375
#guard (unincorporatedProfitsCharge Salaries.p25 gSole300.household 0 { age := 40, selfEmployment := 300000 }).map (·.due) == some 18375
#guard (decideForGlobal Y2026.p26 gSole300 21375).optimalTotal == 8000
#guard (decideForGlobal Salaries.p25 gSole300 18375).optimalTotal == 6420

-- IRD example2627.pdf Example 3 (Mr. & Mrs. Wong: joint wages 920,000, VHIS 8,000, domestic rents 120,000, newborn age 0 in 2025/26 -> age 1 in 2026/27, 1 parent 60+ residing & 1 parent 55-59 residing):
def hIrdEx3_25 : HouseholdLine :=
  { id := "ex3", married := true, adults := [{ age := 66, wages := 600000 }, { age := 66, wages := 320000 }],
    children := [{ age := 0 }],
    raw := Json.mkObj [
      ("domesticRents", toJson (120000 : Int)),
      ("vhisPremiums", toJson (8000 : Int)),
      ("adults", Json.arr #[
        Json.mkObj [("dependentParents60Residing", toJson (1 : Nat)), ("dependentParents55To59Residing", toJson (1 : Nat))],
        Json.mkObj []])] }
def hIrdEx3_26 : HouseholdLine := { hIrdEx3_25 with children := [{ age := 1 }] }
-- provenance: official-example (IRD example2627.pdf Example 3 pp. 3-4)
#guard (Salaries.compute Salaries.p25 hIrdEx3_25).total == 2800
#guard (Salaries.compute Y2026.p26 hIrdEx3_26).total == 1420

-- IRD example2627.pdf Example 4 (Mr. Ho: married, housewife spouse, wages 5,300,000, homeLoanInterest 100,000, elderlyCareExpenses 110,000 -> capped at 100,000 in 2025/26 and 110,000 in 2026/27):
def hIrdEx4 : HouseholdLine :=
  { id := "ex4", married := true, adults := [{ age := 66, wages := 5300000 }, { age := 66 }],
    raw := Json.mkObj [
      ("homeLoanInterest", toJson (100000 : Int)),
      ("adults", Json.arr #[Json.mkObj [("elderlyCareExpenses", toJson (110000 : Int))], Json.mkObj []])] }
-- provenance: official-example (IRD example2627.pdf Example 4 pp. 5-6)
#guard (Salaries.compute Salaries.p25 hIrdEx4).total == 763000
#guard (Salaries.compute Y2026.p26 hIrdEx4).total == 764400

-- 3. High-earning sole proprietor (`selfEmployment = 6,000,000`, `homeLoanInterest = 100,000`, `age = 66`, 2026/27):
--    Schedular Part 4 Profits Tax = 2,000,000 * 7.5 % + 4,000,000 * 15 % = 750,000 (s. 26E NOT deductible under Part 4!).
--    Part 7 PA = standard rate on (6,000,000 - 100,000 = 5,900,000) = 750,000 + 900,000 * 16 % = 894,000 (> 750,000).
--    Rational taxpayer rejects PA and pays $750,000!
def gSole6M : CanonGlobal :=
  CanonGlobal.ofCanon { id := "sp6m", adults := [{ age := 66, selfEmployment := 6000000 }],
                        raw := Json.mkObj [("homeLoanInterest", toJson (100000 : Int))] }
-- provenance: statute (IRO s. 14 (2) (b), Sch. 8A vs s. 43 (1A) Sch. 1 (a): $750,000 schedular Profits Tax beats $894,000 two-tiered standard-rate PA)
#guard (unincorporatedProfitsCharge Y2026.p26 gSole6M.household 0 { age := 66, selfEmployment := 6000000 }).map (·.due) == some 750000
#guard (decideForGlobal Y2026.p26 gSole6M 750000).mode == .schedular
#guard (decideForGlobal Y2026.p26 gSole6M 750000).optimalTotal == 750000

-- 4. Landlord with rental property mortgage interest (`s. 42 (1)` proviso):
--    `rentalIncome = 300,000` (NAV = 240,000, Schedular Property Tax = 36,000), `rentalLoanInterest = 100,000`, `age = 66`, 2026/27:
--    PA Total Income = 240,000 - 100,000 = 140,000 < 145,000 Basic Allowance -> PA tax = $0 (full $36,000 refunded!).
def gLandlord : CanonGlobal :=
  CanonGlobal.ofCanon { id := "ll", adults := [{ age := 66 }], rentalIncome := 300000,
                        raw := Json.mkObj [("rentalLoanInterest", toJson (100000 : Int))] }
-- provenance: statute (IRO s. 42 (1) proviso, s. 42A (1), s. 43 (2)-(3): NAV $240,000 less $100,000 let-property interest = $140,000 below $145,000 basic allowance; $36,000 Property Tax refunded)
#guard (decideForGlobal Y2026.p26 gLandlord 36000).mode == .singlePA
#guard (decideForGlobal Y2026.p26 gLandlord 36000).optimalTotal == 0
#guard (chargesFromDecision Y2026.p26 (decideForGlobal Y2026.p26 gLandlord 36000)).map (·.due) == [-36000]

-- 5. Salaried employee with side-business loss (`s. 42 (2) (b)`: `wages = 500,000`, `selfEmployment = -200,000`, `age = 66`, 2026/27):
--    Schedular Salaries Tax on 500,000 - 145,000 = 355,000 -> 42,350.
--    Personal Assessment offsets the $200,000 Part 4 loss: 500,000 - 200,000 - 145,000 = 155,000 -> $9,700!
def gLoss : CanonGlobal :=
  CanonGlobal.ofCanon { id := "loss", adults := [{ age := 66, wages := 500000, selfEmployment := -200000 }] }
-- provenance: statute (IRO s. 42 (2) (b), Sch. 2, Sch. 4 2026/27: $200,000 Part 4 loss offsets $500,000 employment income under PA to NCI $155,000 -> $9,700)
#guard (decideForGlobal Y2026.p26 gLoss 42350).mode == .singlePA
#guard (decideForGlobal Y2026.p26 gLoss 42350).optimalTotal == 9700

-- 6. 2025/26 multi-schedule s. 100 reduction crossover (`2 x $3,000` schedular reductions beat `1 x $3,000` PA reduction):
--    `wages = 220,000` (Salaries gross 2,320 - 2,320 = 0) + `selfEmployment = 40,000` (Profits gross 3,000 - 3,000 = 0), age 66:
--    Schedular total = $0; PA total = 6,800 - 3,000 = $3,800 -> PA rejected, stays at $0!
def gDualCut25 : CanonGlobal :=
  CanonGlobal.ofCanon { id := "cut25", adults := [{ age := 66, wages := 220000, selfEmployment := 40000 }] }
-- provenance: statute (IRO s. 100 (1), (2), (4), Sch. 43 2025/26: separate Salaries + Profits reductions of $2,320 + $3,000 yield $0 schedular tax vs $3,800 under single-cap PA)
#guard (decideForGlobal Salaries.p25 gDualCut25 0).mode == .schedular
#guard (decideForGlobal Salaries.p25 gDualCut25 0).optimalTotal == 0

end CnhkGlobal.PersonalAssessment
