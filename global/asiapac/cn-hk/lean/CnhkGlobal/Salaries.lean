import TaxKernel.Global
import TaxKernel.WellFormed

/-!
# Hong Kong SAR: salaries tax (Inland Revenue Ordinance, Cap. 112, Parts 3, 4A and 5)

One year of assessment per `Params`; the PIT line of the key labelled 2025 is the year of assessment 2025/26
(1.4.2025-31.3.2026), `p25` below; key 2026 (2026/27) is `CnhkGlobal.Y2026.p26`. Read in the HKLII consolidations of
Cap. 112 (versions of 25.7.2025, id 51521, and 22.5.2026, id 55836, the latest on 23.11.2026) and Cap. 485 (versions
of 23.5.2025 and 5.10.2026), supplementary reproductions, not official consolidations.
Official sources for subsequent changes are identified beside the rule and in the owner source packets.

* **s. 8 (1)**: salaries tax on income from an office or employment and from any pension; here the adults' `wages`
  and `pension` (all taken as arising in Hong Kong, s. 8 (1A)).
* **s. 12B, s. 13**: tax at the Sch. 2 rates on the net chargeable income (net assessable income less Part 4A
  deductions and Part 5 allowances), but not more than the standard rate on the net income before allowances
  (s. 13 (2)); **Sch. 2** "for the year of assessment 2018/19 and for each year after that year": 2 / 6 / 10 / 14 %
  on four bands of $50,000, 17 % on the remainder; **Sch. 1 (a)** "for the year of assessment 2024/25 and for each
  year after that year": 15 % on the first $5,000,000, 16 % on the remainder.
* **Part 4A**: s. 26G (mandatory MPF contributions as an employee, at most $18,000, Sch. 3B item 5), s. 26S
  (voluntary MPF contributions, at most $60,000 with annuity premiums, Sch. 3F) for the household's
  `pensionContributions`, s. 26C (approved charitable donations, at least $100 in all, at most 35 % of the
  assessable income, s. 26C (2A)) for `charitable`. The household's two amounts are split equally between the
  adults with assessable income.
* **MPF Schemes Ordinance (Cap. 485)** s. 7A (4), (5), (7), Sch. 2 and 3, s. 2 "relevant employee" (18 to below
  65): 5 % of the wages from $7,100 a month ($85,200 a year) up to $30,000 a month ($360,000 a year).
* **Part 5, Sch. 4**: basic (s. 28), married person's (s. 29: the spouse has no assessable income, or the couple
  elects joint assessment), child (s. 31 (1): under 18; 18 to 24 in full-time education, line field `"student"`;
  18 or over and disabled, `"disabled"`), the additional child allowance in the year of birth (s. 31 (1A): age 0)
  and from 2026/27 in the next year (s. 31 (1B): age 1), at most nine children each (s. 31 (5)); single parent
  (s. 32: sole/predominant care, child-allowance entitlement, no married-not-apart period; one allowance). Ages are read as at the end of the year of assessment (IRD 2026-27 Budget
  page: "all children under the age of two by the end of the year of assessment").
* **s. 10 (2), (3)**: spouses are assessed separately unless they elect joint assessment; the election is taken
  where the law allows it (one spouse's deductions and allowances exceed the income, or both have net chargeable
  income) and it lowers the tax. All child allowances go to one spouse (s. 31 (3)): the one that lowers the tax.
* **s. 100 (1), Sch. 43**: 2025/26, 100 % of the tax, at most $3,000 per assessment (a jointly assessed couple
  has one, IRD 2026-27 Budget page).
Whole dollars, cents dropped. Not modelled (no household input): the other deductions and allowances listed in
`notModelled`; profits tax of an unincorporated business and personal assessment (listed per line).
-/

namespace CnhkGlobal.Salaries
open TaxKernel TaxKernel.Global Lean

/-- The figures of one year of assessment. -/
structure Params where
  ya : String
  /-- Sch. 2: rates on the net chargeable income -/
  bands : Schedule
  /-- Sch. 1 (a): standard rates on the net income (s. 13 (2)) -/
  standard : Schedule
  /-- Sch. 4: s. 28, s. 29, s. 31 (1), (1A), (1B), s. 32 -/
  basic : Int
  married : Int
  child : Int
  childBirth : Int
  childNext : Int
  childMax : Nat := 9
  singleParent : Int
  /-- IRO s. 30B, Sch. 4: official annual table publishes $37,500 on both year keys. -/
  sibling : Int := 37500
  /-- GovHK Sch. 4 2025/26: "who is 55 years old or above but below 60", $25,000. -/
  ascendant55To59 : Int := 25000
  /-- GovHK Sch. 4 2025/26: "who is 60 years old or above" or under 60 Scheme-eligible, $50,000. -/
  ascendant60OrScheme : Int := 50000
  /-- Sch. 3C: "2020/21 to 2025/26", annual care deduction ceiling $100,000. -/
  elderlyCareMax : Int := 100000
  /-- IRO s. 28A, Sch. 4: official annual table separately publishes $75,000 for both year keys. -/
  personalDisability : Int := 75000
  /-- IRO s. 31A, Sch. 4: disabled dependant amount separately read as $75,000 on both keys. -/
  disabledDependant : Int := 75000
  /-- Sch. 3B item 5, Sch. 3F -/
  mpfMax : Int := 18000
  tvcMax : Int := 60000
  /-- s. 26C (1), (2A) -/
  donationBp : Int := 3500
  donationMin : Int := 100
  /-- s. 100 (1), Sch. 43: percentage (bp) and cap; 0 = no reduction for the year -/
  cutBp : Int := 0
  cutMax : Int := 0
  statute : String

/-- Sch. 2, "For the year of assessment 2018/19 and for each year after that year". -/
def sch2 : Schedule := Schedule.ofList [(0, 200), (50000, 600), (100000, 1000), (150000, 1400), (200000, 1700)]

-- provenance: property (well-formedness of the parameter record)
theorem sch2_valid : TaxKernel.Schedule.wf sch2 = true := by decide
/-- Sch. 1 (a), "For the year of assessment 2024/25 and for each year after that year" (10 of 2024 s. 19). -/
def sch1 : Schedule := Schedule.ofList [(0, 1500), (5000000, 1600)]

-- provenance: property (well-formedness of the parameter record)
theorem sch1_valid : TaxKernel.Schedule.wf sch1 = true := by decide

/-- The year of assessment 2025/26 (key 2025): Sch. 4 "For the years of assessment 2023/24 to 2025/26 inclusive";
Sch. 43 "For the year of assessment 2025/26" (added by Ord. 2 of 2026 s. 6). -/
def p25 : Params :=
  { ya := "2025/26", bands := sch2, standard := sch1,
    basic := 132000, married := 264000, child := 130000, childBirth := 130000, childNext := 0, singleParent := 132000,
    cutBp := 10000, cutMax := 3000,
    statute := "IRO (Cap. 112) ss. 8, 10, 12B, 13, Sch. 2 (2018/19 on), Sch. 1 (a) (2024/25 on: 15 % to $5,000,000, 16 %); ss. 26C, 26G, 26S, Sch. 3B, 3F; ss. 28, 29, 31, 32, Sch. 4 (2023/24 to 2025/26); s. 100 (1), Sch. 43 (2025/26: 100 %, at most $3,000; Ord. 2 of 2026); MPF Schemes Ordinance (Cap. 485) s. 7A, Sch. 2, 3" }

/-- One assessment (a person, or a jointly assessed couple). -/
structure Assessed where
  who : String
  income : Int
  deductions : Int
  netIncome : Int
  allowances : Int
  nci : Int
  progressive : Int
  standard : Int
  gross : Int
  cut : Int
  due : Int

/-- s. 12B, s. 13 (1), (2), s. 100 (1): deductions (at most the income), allowances, the lower of the progressive and the
standard-rate tax, less the year's reduction. -/
def assess (p : Params) (who : String) (income ded allow : Int) : Assessed :=
  let inc := pos income
  let d := min (pos ded) inc
  let ni := inc - d
  let nci := pos (ni - pos allow)
  let prog := p.bands.tax {} nci
  let std := p.standard.tax {} ni
  let g := min prog std
  let cut := min (g * p.cutBp / BP) p.cutMax
  { who, income := inc, deductions := d, netIncome := ni, allowances := pos allow, nci, progressive := prog,
    standard := std, gross := g, cut, due := g - cut }

/-- Cap. 485 Sch. 2 item 1 (a) and Sch. 3 item 1 (a), as a year: $7,100 and $30,000 a month. -/
def mpfMinYear : Int := 85200
def mpfMaxYear : Int := 360000

/-- Cap. 485 s. 7A (4), (5), (7) and s. 2 ("relevant employee": 18 or over and below 65): the employee's mandatory
contribution, 5 % of the relevant income up to the maximum level, none below the minimum level. -/
def mpfMandatory (age : Nat) (wages : Int) : Int :=
  if age < 18 || age ≥ 65 then 0
  else if pos wages < mpfMinYear then 0
  else min (pos wages) mpfMaxYear * 500 / BP

/-! ## Reading the line (never a panicking accessor) -/

def jget (j : Json) (k : String) : Json := match j.getObjVal? k with | .ok v => v | .error _ => Json.null
def jflag (j : Json) (k : String) : Option Bool := match jget j k with | .bool b => some b | _ => none
def jnum (j : Json) : Int := match j with | .num n => numToInt n | _ => 0
def jstr (j : Json) : String := match j with | .str s => s | _ => ""

/-- The line's own record of child `i` (for `"student"` and `"disabled"`). -/
def childRaw (c : HouseholdLine) (i : Nat) : Json :=
  match jget c.raw "children" with
  | .arr a => (a[i]?).getD Json.null
  | _ => Json.null

/-- s. 31 (1) (a)-(c). -/
def childEligible (c : HouseholdLine) (i : Nat) (age : Nat) : Bool :=
  age < 18 || (age < 25 && jflag (childRaw c i) "student" == some true) || jflag (childRaw c i) "disabled" == some true

/-- A child of 18 or over whose education or disability the line does not give. -/
def childUnknown (c : HouseholdLine) (i : Nat) (age : Nat) : Bool :=
  age ≥ 18 && !childEligible c i age && (jflag (childRaw c i) "disabled").isNone
    && (age ≥ 25 || (jflag (childRaw c i) "student").isNone)

def eligibleAges (c : HouseholdLine) : List Nat :=
  (c.children.zipIdx.filter fun (ch, i) => childEligible c i ch.age).map (·.1.age)

/-- s. 31 (1), (1A), (1B), (5): nine children at most in each item. -/
def childAllowance (p : Params) (c : HouseholdLine) : Int :=
  let a := eligibleAges c
  let n (k : Nat) : Int := Int.ofNat (min k p.childMax)
  n a.length * p.child + n (a.filter (· == 0)).length * p.childBirth + n (a.filter (· == 1)).length * p.childNext

/-- Official GovHK allowances (22 May 2026), IRD FAQ Q32; IRO s. 32 (1)-(3), unchanged
in both held year versions: "sole or predominant care", not merely monetary maintenance.
The factual care enum records role and period; caregiverAdult is the zero-based adult index.
Only whole-year care is computed here. Part-year entitlements and Commissioner apportionment
are not inferred. s. 32 (2) (a) excludes a married-not-apart period at any time in the year. -/
def adultRaw (c : HouseholdLine) (i : Nat) : Json :=
  match jget c.raw "adults" with
  | .arr a => (a[i]?).getD Json.null
  | _ => Json.null

/-- IRO s. 26G (1), (2), (3) (b); IRD MPF FAQ Q1 and GovHK (May 2026):
actual mandatory employee payments in the assessment year, excluding Part 4 overlap.
GovHK: "2020/21 onwards" / "Maximum deduction ($)" / "18,000", both year keys.
The record classifies actual employee mandatory MPF payments, not voluntary or ROR deposits. -/
def actualMpfEmployeePayments (p : Params) (c : HouseholdLine) (i : Nat) : Option (Int × Int) :=
  let r := jget (adultRaw c i) "mandatoryMpfEmployeePayments"
  match (jget r "amountPaid").getNat?, (jget r "amountOfThosePaymentsAllowableUnderPart4").getNat? with
  | .ok paid, .ok overlap =>
      if jstr (jget r "yearOfAssessment") == p.ya && overlap <= paid then
        some (Int.ofNat paid, Int.ofNat overlap) else none
  | _, _ => none

/-- IRO s. 26G (1), (2), (3) (a), Sch. 3B; official IRD MPF FAQ Q2 and
GovHK MPF deductions (May 2026): "the amount deductible is the lesser of two amounts".
IRD PAM61(e), August 2026: "Mandatory Contributions to Recognized Retirement Schemes",
2024/25 and 2025/26 / 2026/27 and onwards: $18,000 ("until superseded").
The supplied hypothetical value is a separately established annual employee payment
liability, not a tax deduction or a calculation from annual wages. This subset requires
actual MPF payments known zero, actual Part 4 overlap zero, and no generic TVC aggregate. -/
def recognisedRetirementEmployeeDeduction (p : Params) (c : HouseholdLine) (i : Nat) : Option Int :=
  let r := jget (adultRaw c i) "recognisedOccupationalRetirementEmployeePayments"
  match (jget r "amountPaid").getNat?,
      (jget r "hypotheticalMandatoryEmployeePaymentsIfMpf").getNat?,
      (jget r "amountOfThosePaymentsAllowableUnderPart4").getNat? with
  | .ok paid, .ok hypothetical, .ok overlap =>
      if jstr (jget r "yearOfAssessment") == p.ya &&
          jflag r "mpfExemptionInForce" == some true && overlap == 0 &&
          actualMpfEmployeePayments p c i == some (0, 0) && c.pensionContributions == 0 then
        some (min (Int.ofNat paid) (min (Int.ofNat hypothetical) p.mpfMax)) else none
  | _, _, _ => none

def employeeRetirementDeductionBase (p : Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  match recognisedRetirementEmployeeDeduction p c i with
  | some deduction => deduction
  | none =>
      match actualMpfEmployeePayments p c i with
      | some (paid, overlap) => paid - overlap
      | none => mpfMandatory a.age a.wages

def mpfEmployeeAmountPaid (p : Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  match actualMpfEmployeePayments p c i with
  | some (paid, _) => paid
  | none => mpfMandatory a.age a.wages

/-- IRO s. 28A; official GovHK allowances (22 May 2026): eligibility under the
Government's Disability Allowance Scheme in the assessment year, not benefit receipt or
physical disability alone. This fact represents the full statutory Scheme conditions. -/
def personalDisabilityAllowance (p : Params) (c : HouseholdLine) (adult : Nat) : Int :=
  if jflag (adultRaw c adult) "governmentDisabilityAllowanceEligible" == some true then p.personalDisability else 0

/-- IRO s. 31A (1), (3), (4) (d); child disability allowance follows the child
allowance recipient. Actual Scheme eligibility, not the child's physical-disability flag.
More than nine eligible children require an explicit child-allowance selection, not inferred. -/
def childDisabilityUnpriced (p : Params) (c : HouseholdLine) : Bool :=
  (eligibleAges c).length > p.childMax || (!c.married && c.adults.length > 1) ||
    (c.married && c.adults.zipIdx.any (fun (_, i) => jflag (adultRaw c i) "livedApartFromSpouseThroughoutYear" == some true))

def disabledChildAllowance (p : Params) (c : HouseholdLine) : Int :=
  if childDisabilityUnpriced p c then 0
  else Int.ofNat ((c.children.zipIdx.filter fun (ch, i) => childEligible c i ch.age &&
      jflag (childRaw c i) "governmentDisabilityAllowanceEligible" == some true).length) * p.disabledDependant

def careAdult (c : HouseholdLine) (i : Nat) : Option Nat :=
  match jget (childRaw c i) "caregiverAdult" with
  | .num n => let v := numToInt n
              if Json.num n == toJson v && v ≥ 0 && v < Int.ofNat c.adults.length then some v.toNat else none
  | _ => none

def fullYearCare (c : HouseholdLine) (i : Nat) : Bool :=
  ["soleThroughoutYear", "predominantThroughoutYear"].contains (jstr (jget (childRaw c i) "care"))

def singleParentAllowance (p : Params) (c : HouseholdLine) (adult : Nat) : Int :=
  if c.married || jflag (adultRaw c adult) "marriedNotApartDuringYear" == some true then 0
  else if c.children.zipIdx.any (fun (ch, i) => childEligible c i ch.age &&
      fullYearCare c i && careAdult c i == some adult) then p.singleParent else 0

def careUnpriced (c : HouseholdLine) (i : Nat) : Bool :=
  let role := jstr (jget (childRaw c i) "care")
  if ["maintenanceOnly", "none"].contains role then false
  else !fullYearCare c i || (careAdult c i).isNone

/-- s. 8 (1) (a), (b): assessable income of an adult. -/
def income (a : Adult) : Int := pos a.wages + pos a.pension

/-- IRO s. 8 (2) (cb), unchanged on both year keys; official IRD MPF FAQ Q11:
"the withdrawal ... of his accrued benefits attributable to mandatory contributions
is not assessable to tax". The actual approved-trustee release ground and already
included mandatory-benefit component must be supplied. This living-person subset
does not route death/estate receipts or exempt voluntary benefits or ordinary pensions. -/
def mandatoryMpfBenefitExclusion (p : Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Option Int :=
  let r := jget (adultRaw c i) "mpfMandatoryAccruedBenefitReceipt"
  match (jget r "amountReceived").getNat?, (jget r "amountIncludedInPension").getNat? with
  | .ok received, .ok included =>
      if jstr (jget r "yearOfAssessment") == p.ya &&
          jflag r "approvedMpfTrustee" == some true &&
          ["retirement", "incapacity", "terminalIllness", "permanentDepartureHongKong"].contains (jstr (jget r "receiptGround")) &&
          included <= received && Int.ofNat included <= pos a.pension then
        some (Int.ofNat included) else none
  | _, _ => none

def assessableIncome (p : Params) (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  income a - (mandatoryMpfBenefitExclusion p c i a).getD 0

/-- A household amount split between the adults with assessable income. -/
def share (x : Int) (e1 e2 : Bool) : Int × Int :=
  if e1 && e2 then (half1 x, half2 x) else if e1 then (x, 0) else if e2 then (0, x) else (0, 0)

/-- Part 4A deductions of one person (s. 26G / Sch. 3B, s. 26S / Sch. 3F, s. 26C (2) (a) (ii) (A)). -/
def ownDed (p : Params) (inc mpf tvc gift : Int) : Int :=
  min (pos mpf) p.mpfMax + min (pos tvc) p.tvcMax + min (pos gift) (pos inc * p.donationBp / BP)

def total (xs : List Assessed) : Int := isum (xs.map (·.due))

/-- L057 (reviewer D5 2026-12-12): salaries tax assessment of a couple: one person, joint, or separate (IRO s. 10). -/
inductive HkAssessment where
  | single | joint | separate
  deriving Repr, Inhabited, DecidableEq
def HkAssessment.label : HkAssessment → String
  | .single => "single" | .joint => "joint" | .separate => "separate"

structure Result where
  /-- L057 (reviewer D5 2026-12-12): the assessment chosen (was its label as a String) -/
  mode : HkAssessment
  childTo : String
  items : List Assessed

/-- IRO s. 29 (1) (b) (i) (B); official GovHK and IRD DIPN18 para. 45:
the zero-salaries-income spouse must not have elected separate personal assessment.
This flag records the actual statutory election, not general allowance confirmation. -/
def zeroIncomeSpouseAllowance (p : Params) (c : HouseholdLine) (spouse : Nat) : Int :=
  if jflag (adultRaw c spouse) "personalAssessmentElectedSeparately" == some true then p.basic else p.married

/-- IRO s. 31A (4) (a); official GovHK and IRD DIPN18 para. 62:
dependent spouse allowance is additional to an established married person's allowance.
Only a cohabiting two-spouse, zero-salaries-income dependent case is computed here;
joint nominated-spouse or separated-spouse support cases remain unpriced. -/
def disabledSpouseAllowance (p : Params) (c : HouseholdLine) (spouse : Nat) : Int :=
  if !c.married || c.adults.length != 2 then 0
  else if assessableIncome p c spouse ((c.adults[spouse]?).getD {}) > 0 then 0
  else if jflag (adultRaw c spouse) "governmentDisabilityAllowanceEligible" != some true then 0
  else if jflag (adultRaw c spouse) "personalAssessmentElectedSeparately" == some true then 0
  else if c.adults.zipIdx.any (fun (_, i) => jflag (adultRaw c i) "livedApartFromSpouseThroughoutYear" == some true) then 0
  else p.disabledDependant

/-- The taxpayer's factual sibling records, not inferred from household children. -/
def siblingsRaw (c : HouseholdLine) : List Json :=
  match jget c.raw "dependentSiblings" with | .arr a => a.toList | _ => []

/-- Actual eligible-person count, including the taxpayer; 0/absent does not establish one. -/
def singleEligibleClaimant (a : Json) (field : String) : Bool :=
  match (jget a field).getNat? with | .ok n => n == 1 | .error _ => false

/-- IRO s. 33: actual single eligible claimant or the specific competing-claim allocation. -/
def siblingAllocation (r : Json) : Bool :=
  let a := jget r "allocation"
  jstr (jget a "selectedAllowance") == "sibling" &&
    jstr (jget a "selectedClaimant") == "adult1" &&
    ((jstr (jget a "reason") == "siblingAndChildClaims" &&
        jflag a "commissionerSatisfiedAgreement" == some true) ||
      (jstr (jget a "reason") == "soleEligibleClaimant" &&
        singleEligibleClaimant a "eligibleSiblingOrChildClaimantCount"))

/-- IRO s. 30B (3) (b): actual taxpayer relationship and Hong Kong adoption recognition. -/
def siblingRelationship (r : Json) : Bool :=
  let rel := jstr (jget r "relationship")
  ["fullBloodSibling", "halfBloodSibling", "stepSibling"].contains rel ||
    (rel == "adoptedSibling" && jflag r "adoptionRecognisedByHongKongLaw" == some true) ||
    (rel == "naturalChildOfTaxpayerAdoptiveParent" &&
      jflag r "taxpayerAdoptionRecognisedByHongKongLaw" == some true)

/-- IRO ss. 30B and 33: qualifying care episode and a unique, allocated sibling.
Spouse relationships/other households/unresolved claimant situations remain unpriced. -/
def siblingEligible (c : HouseholdLine) (r : Json) : Bool :=
  let key := jstr (jget r "personKey")
  let ageOk := match (jget r "ageAtCare").getNat? with
    | .ok age => age < 18 || (age < 25 && jflag r "fullTimeEducationAtCare" == some true) ||
        (age >= 18 && jflag r "incapacitatedForWorkAtCare" == some true)
    | .error _ => false
  !c.married && c.adults.length == 1 && c.children.isEmpty && key != "" &&
    ((siblingsRaw c).filter (fun x => jstr (jget x "personKey") == key)).length == 1 &&
    siblingRelationship r &&
    -- s. 33 (1A) (b): known child-apportionment grants conflict with a sibling allowance.
    (jget r "childAllowanceApportionmentGrantedCount" == Json.null ||
      (match (jget r "childAllowanceApportionmentGrantedCount").getNat? with
       | .ok n => n == 0 | .error _ => false)) &&
    ["sole", "predominant"].contains (jstr (jget r "care")) &&
    jflag r "unmarriedAtCare" == some true && ageOk && siblingAllocation r

def siblingAllowance (p : Params) (c : HouseholdLine) : Int :=
  Int.ofNat ((siblingsRaw c).filter (siblingEligible c)).length * p.sibling

/-- IRO ss. 31A (1), (4) (e), 33 (2): separate actual DDA allocation and Scheme status. -/
def disabledSiblingAllowance (p : Params) (c : HouseholdLine) : Int :=
  let eligible (r : Json) : Bool :=
    let a := jget r "disabledAllocation"
    -- ss. 31A (2), 33 (2): a competing-claim finding cannot waive child apportionment.
    let noChildApportionment := match (jget r "childAllowanceApportionmentGrantedCount").getNat? with
      | .ok n => n == 0 | .error _ => false
    let multipleCount := match (jget a "eligibleDisabledDependantClaimantCount").getNat? with
      | .ok n => n >= 2 | .error _ => jget a "eligibleDisabledDependantClaimantCount" == Json.null
    siblingEligible c r && jflag r "governmentDisabilityAllowanceEligible" == some true &&
      jstr (jget a "selectedAllowance") == "disabledDependant" &&
      jstr (jget a "selectedClaimant") == "adult1" &&
      ((jstr (jget a "reason") == "multipleDisabledDependantClaims" && noChildApportionment && multipleCount &&
          jflag a "commissionerSatisfiedAgreement" == some true) ||
        (jstr (jget a "reason") == "soleEligibleClaimant" &&
          singleEligibleClaimant a "eligibleDisabledDependantClaimantCount"))
  Int.ofNat ((siblingsRaw c).filter eligible).length * p.disabledDependant

/-- Actual taxpayer parent/grandparent facts; no relation inferred from household adults. -/
def ascendantsRaw (c : HouseholdLine) : List Json :=
  match jget c.raw "dependentAscendants" with | .arr a => a.toList | _ => []

/-- IRO ss. 2 (1), 27 (3): actual taxpayer and parent adoption for each grandparent link. -/
def grandparentAdoptionRelationship (r : Json) : Bool :=
  let rel := jstr (jget r "relationship")
  let taxpayer := jflag r "taxpayerAdoptionRecognisedByHongKongLaw" == some true
  let parent := jflag r "parentAdoptionRecognisedByHongKongLaw" == some true
  (rel == "naturalParentOfTaxpayerAdoptiveParent" && taxpayer) ||
    (rel == "adoptiveParentOfTaxpayerNaturalParent" && parent) ||
    (rel == "adoptiveParentOfTaxpayerAdoptiveParent" && taxpayer && parent) ||
    (rel == "adoptiveParentOfTaxpayerStepParent" && parent)

def ascendantCategory (r : Json) : String :=
  let rel := jstr (jget r "relationship")
  if ["naturalParent", "stepParent"].contains rel ||
      (rel == "adoptiveParent" && jflag r "taxpayerAdoptionRecognisedByHongKongLaw" == some true) then "parent"
  else if ["naturalGrandparent", "stepGrandparent"].contains rel || grandparentAdoptionRelationship r then "grandparent" else ""

/-- IRO s. 26D (5) (a), (c), (e), (f): selected sole-person care payments to a Cap. 459 or 613 licensed HK home, Cap. 613 certificate-covered home, or supplied Cap. 459 s. 3 (a), (b) public or sole-medical-use home, or licensed or certificate-covered qualifying treatment or completed-treatment rehabilitation centre. -/
def elderlyCareDeductionFor (p : Params) (c : HouseholdLine) (r : Json) : Int :=
  let e := jget r "elderlyResidentialCare"
  let a := jget e "allocation"
  let key := jstr (jget r "personKey")
  let sole := match (jget a "eligibleResidentialCareExpenseClaimantCount").getNat? with
    | .ok n => n == 1 | .error _ => false
  let grantNone := match (jget r "elderlyResidentialCareDeductionAllowedCount").getNat? with
    | .ok n => n == 0 | .error _ => false
  let allowanceNone := match (jget e "parentOrGrandparentAllowanceAllowedCount").getNat? with
    | .ok n => n == 0 | .error _ => false
  let ageOk := match (jget r "ageAtQualifyingTime").getNat?, (jget r "maximumAgeDuringYear").getNat? with
    | .ok age, .ok maximum => maximum >= age &&
        (maximum >= 60 || jflag r "governmentDisabilityAllowanceEligibleAtAnyTimeDuringYear" == some true)
    | _, _ => false
  -- Cap. 459 ss. 2 (1), 3 (a): more than five age-60 habitual resident care recipients,
  -- and actual maintenance and control by the same Government or Housing Authority.
  let residentCarePopulation := match (jget e "minimumHabitualResidentCareRecipientsAge60OrMoreDuringCare").getNat? with
    | .ok n => n > 5 | .error _ => false
  let maintainedBy := jstr (jget e "maintainedBy")
  let publicHomeAuthority := ["hongKongGovernment", "hongKongHousingAuthority"].contains maintainedBy &&
    jstr (jget e "controlledBy") == maintainedBy
  -- Cap. 566 s. 2: four or more actual voluntary completed-treatment rehabilitation residents.
  let rehabilitationPopulation := match (jget e "minimumVoluntaryResidentsWhoCompletedDrugDependenceTreatmentAndAreInRehabilitationDuringCare").getNat? with
    | .ok n => n >= 4 | .error _ => false
  -- Cap. 566 s. 2 (a): actual voluntary treatment residents, with supplied clinical/drug-class facts.
  let treatmentPopulation := match (jget e "minimumVoluntaryResidentsUndergoingDrugDependenceTreatmentDuringCare").getNat? with
    | .ok n => n >= 4 | .error _ => false
  -- Cap. 566 ss. 4 (2), 8 (3) (a), 9 (3) (a): actual permission throughout paid care.
  let treatmentCentrePermission := jflag e "cap566LicenceInForceForCare" == some true ||
    jflag e "cap566CertificateInForceForCare" == some true
  let eligible := !c.married && c.adults.length == 1 && c.children.isEmpty &&
    key != "" && ascendantCategory r != "" &&
    ((ascendantsRaw c).filter (fun x => jstr (jget x "personKey") == key)).length == 1 &&
    !((siblingsRaw c).any (fun x => jstr (jget x "personKey") == key)) && ageOk &&
    grantNone && allowanceNone && sole &&
    jstr (jget a "selectedDeduction") == "elderlyResidentialCare" &&
    jstr (jget a "selectedClaimant") == "adult1" && jstr (jget e "payer") == "adult1" &&
    ["home", "personActingForHome"].contains (jstr (jget e "payee")) &&
    jflag e "careReceivedDuringAssessmentYear" == some true &&
    jflag e "homeInHongKong" == some true &&
    (((jstr (jget e "licenceBasis") == "cap459Licence" || jstr (jget e "licenceBasis") == "cap613Licence") &&
      jflag e "licenceInForceForCare" == some true) ||
     (jstr (jget e "licenceBasis") == "cap613CertificateOfExemption" &&
      jflag e "certificateOfExemptionInForceForCare" == some true) ||
     (jstr (jget e "licenceBasis") == "cap459Section3GovernmentHome" &&
      residentCarePopulation && publicHomeAuthority) ||
     (jstr (jget e "licenceBasis") == "cap459Section3MedicalHome" && residentCarePopulation &&
      jflag e "premisesUsedSolelyForMedicalTreatmentDuringCare" == some true &&
      jflag e "medicalTreatmentRecipientsRequireTreatment" == some true) ||
     (jstr (jget e "licenceBasis") == "cap459Section3TreatmentCentre" && rehabilitationPopulation &&
      treatmentCentrePermission &&
      jflag e "premisesProvidesDrugDependenceRehabilitationDuringCare" == some true &&
      jflag e "samePlaceResidentialAccommodationForThoseRehabilitationResidentsDuringCare" == some true) ||
     (jstr (jget e "licenceBasis") == "cap459Section3TreatmentCentre" && treatmentPopulation &&
      treatmentCentrePermission &&
      jflag e "premisesProvidesDrugDependenceTreatmentDuringCare" == some true &&
      jflag e "samePlaceResidentialAccommodationForThoseTreatmentResidentsDuringCare" == some true &&
      jflag e "treatmentResidentsInPsychophysicalStateRequiringUsualOrIncreasingDosesToPreventWithdrawalDuringCare" == some true &&
      jflag e "withdrawalPreventionSubstancesAreDangerousDrugsWithinCap134" == some true))
  if !eligible then 0 else
    match (jget e "residentialCarePaymentsExcludingMedicalAndPrivateExpenses").getNat?,
          (jget e "reimbursementsOfThosePayments").getNat? with
    | .ok paid, .ok reimbursed => min (pos (Int.ofNat paid - Int.ofNat reimbursed)) p.elderlyCareMax
    | _, _ => 0

def elderlyCareDeduction (p : Params) (c : HouseholdLine) : Int :=
  ((ascendantsRaw c).map (elderlyCareDeductionFor p c)).foldl (· + ·) 0

/-- IRO ss. 30/30A (1), (1A): lower band needs the entire year's no-60/no-Scheme facts. -/
def ascendantBand (p : Params) (r : Json) : Int :=
  match (jget r "ageAtQualifyingTime").getNat? with
  | .error _ => 0
  | .ok age =>
    let schemeNow := jflag r "governmentDisabilityAllowanceEligibleAtQualifyingTime"
    let schemeYear := jflag r "governmentDisabilityAllowanceEligibleAtAnyTimeDuringYear"
    let maxOk := match (jget r "maximumAgeDuringYear").getNat? with
      | .ok maximum => maximum >= age
      | .error _ => jget r "maximumAgeDuringYear" == Json.null
    if !maxOk || (schemeNow == some true && schemeYear == some false) then 0
    else if age >= 60 || schemeNow == some true then p.ascendant60OrScheme
    else match (jget r "maximumAgeDuringYear").getNat? with
      | .ok maximum => if maximum >= 55 && maximum < 60 && schemeYear == some false then p.ascendant55To59 else 0
      | .error _ => 0

/-- IRO ss. 30/30A (4): official GovHK "not less than $12,000" or continuous "6 months". -/
def ascendantMaintained (r : Json) : Bool :=
  let money := match (jget r "monetaryMaintenancePaidDuringYear").getNat? with
    | .ok amount => amount >= 12000 | .error _ => false
  let residence := match (jget r "continuousResidenceMonthsWithoutFullConsideration").getNat? with
    | .ok months => months >= 6 && months <= 12 | .error _ => false
  money || residence || jflag r "wholeYearResidenceWithoutFullConsideration" == some true

/-- The sole eligible claimant subset; ss. 30/30A (5), 33 block competing deductions/claims. -/
def ascendantEligible (p : Params) (c : HouseholdLine) (r : Json) : Bool :=
  let key := jstr (jget r "personKey")
  let category := ascendantCategory r
  let deductionNone := match (jget r "elderlyResidentialCareDeductionAllowedCount").getNat? with
    | .ok n => n == 0 | .error _ => false
  let a := jget r "allocation"
  !c.married && c.adults.length == 1 && c.children.isEmpty && key != "" && category != "" &&
    ((ascendantsRaw c).filter (fun x => jstr (jget x "personKey") == key)).length == 1 &&
    !((siblingsRaw c).any (fun x => jstr (jget x "personKey") == key)) &&
    jflag r "ordinarilyResidentInHongKongAtQualifyingTime" == some true && ascendantBand p r > 0 &&
    ascendantMaintained r && deductionNone && elderlyCareDeductionFor p c r == 0 && jstr (jget a "reason") == "soleEligibleClaimant" &&
    jstr (jget a "selectedAllowance") == category && jstr (jget a "selectedClaimant") == "adult1" &&
    singleEligibleClaimant a "eligibleParentOrGrandparentClaimantCount"

def ascendantAllowance (p : Params) (c : HouseholdLine) : Int :=
  ((ascendantsRaw c).filter (ascendantEligible p c)).foldl (fun total r =>
    let amount := ascendantBand p r
    total + amount + if jflag r "wholeYearResidenceWithoutFullConsideration" == some true then amount else 0) 0

/-- IRO s. 31A (1), (4) (b), (c): DDA distinct from the parent/grandparent allowance. -/
def disabledAscendantAllowance (p : Params) (c : HouseholdLine) : Int :=
  let eligible (r : Json) : Bool :=
    let a := jget r "disabledAllocation"
    let scheme := jflag r "governmentDisabilityAllowanceEligibleAtAnyTimeDuringYear" == some true ||
      jflag r "governmentDisabilityAllowanceEligibleAtQualifyingTime" == some true
    -- s. 33 (2): "2 or more persons are eligible" in the actual competing-claim finding.
    let multipleCount := match (jget a "eligibleDisabledDependantClaimantCount").getNat? with
      | .ok n => n >= 2 | .error _ => jget a "eligibleDisabledDependantClaimantCount" == Json.null
    -- s. 31A (2): actual granted child apportionment cannot be inferred away from a parent role.
    let noChildApportionment := match (jget r "childAllowanceApportionmentGrantedCount").getNat? with
      | .ok n => n == 0 | .error _ => false
    let noKnownChildApportionment := noChildApportionment || jget r "childAllowanceApportionmentGrantedCount" == Json.null
    (ascendantEligible p c r || elderlyCareDeductionFor p c r > 0) && scheme &&
      jstr (jget a "selectedAllowance") == "disabledDependant" &&
      jstr (jget a "selectedClaimant") == "adult1" &&
      ((jstr (jget a "reason") == "soleEligibleClaimant" && noKnownChildApportionment && singleEligibleClaimant a "eligibleDisabledDependantClaimantCount") ||
       (jstr (jget a "reason") == "multipleDisabledDependantClaims" && multipleCount && noChildApportionment &&
        jflag a "commissionerSatisfiedAgreement" == some true))
  Int.ofNat ((ascendantsRaw c).filter eligible).length * p.disabledDependant

/-- Read primary key `k1`, falling back to declared global alias `k2` when `k1` is absent or zero. -/
def jnum2 (j : Json) (k1 k2 : String) : Int :=
  let v := jnum (jget j k1)
  if v != 0 then v else jnum (jget j k2)

/-- Maximum age at year-end for a child born on or after 25 October 2023 (IRO ss. 26E (2A) (b) (i), 26Y (5A) (b) (i)). -/
def newbornMaxAge (p : Params) : Nat := if p.ya == "2025/26" then 2 else 3

/-- Sch. 3D / Sch. 3G residence deduction ceiling: $100,000 basic, $120,000 with eligible child born on/after 25 Oct 2023. -/
def residenceCeiling (p : Params) (c : HouseholdLine) : Int :=
  if c.children.any (fun ch => ch.age ≤ newbornMaxAge p) then 120000 else 100000

/-- IRO s. 12 (1) (e), Sch. 3A: expenses of self-education paid by the employee, capped at $100,000 per person. -/
def selfEducationDeduction (c : HouseholdLine) (i : Nat) : Int :=
  min (pos (jnum2 (adultRaw c i) "selfEducationExpenses" "educationExpense")) 100000

/-- IRO s. 26E, Sch. 3D: home loan interest deduction (household aggregate + per-adult claims, capped at the year's dwelling ceiling). -/
def homeLoanInterestAdult (p : Params) (c : HouseholdLine) (i : Nat) : Int :=
  min (pos (jnum (jget (adultRaw c i) "homeLoanInterest"))) (residenceCeiling p c)

def homeLoanInterestHousehold (p : Params) (c : HouseholdLine) : Int :=
  min (pos (jnum (jget c.raw "homeLoanInterest"))) (residenceCeiling p c)

/-- IRO ss. 26X-26Y, Sch. 3G: deduction for domestic rents (household aggregate + per-adult claims, capped at the year's tenancy ceiling). -/
def domesticRentsAdult (p : Params) (c : HouseholdLine) (i : Nat) : Int :=
  min (pos (jnum2 (adultRaw c i) "domesticRents" "qualifyingRent")) (residenceCeiling p c)

def domesticRentsHousehold (p : Params) (c : HouseholdLine) : Int :=
  min (pos (jnum2 c.raw "domesticRents" "qualifyingRent")) (residenceCeiling p c)

/-- IRO s. 26K (3), Sch. 3E: qualifying VHIS premiums, capped at $8,000 per insured person. -/
def vhisFromJson (j : Json) : Int :=
  let perInsured := match jget j "vhisInsuredAmounts" with
    | .arr a => a.toList.foldl (fun acc x => acc + min (pos (jnum x)) 8000) 0
    | _ => 0
  let count := match (jget j "vhisInsuredCount").getNat? with | .ok n => max 1 n | _ => 1
  let lump := min (pos (jnum2 j "vhisPremiums" "healthInsurancePremiums")) (8000 * Int.ofNat count)
  perInsured + lump

def vhisAdult (c : HouseholdLine) (i : Nat) : Int := vhisFromJson (adultRaw c i)
def vhisHousehold (c : HouseholdLine) : Int := vhisFromJson c.raw

/-- IRO ss. 26O, 26S, 26U, Sch. 3F: per-adult qualifying deferred annuity premiums and TVC MPF contributions. -/
def qdapTvcAdultOwn (c : HouseholdLine) (i : Nat) : Int :=
  let r := adultRaw c i
  pos (jnum (jget r "qualifyingAnnuityPremiums")) + pos (jnum2 r "tvcContributions" "pensionContributions")

def qdapHousehold (c : HouseholdLine) : Int :=
  pos (jnum (jget c.raw "qualifyingAnnuityPremiums"))

/-- Direct per-adult elderly residential care expenses (IRO s. 26D, Sch. 3C) when `dependentAscendants` is not used. -/
def directElderlyCareAdult (p : Params) (c : HouseholdLine) (i : Nat) : Int :=
  if !(ascendantsRaw c).isEmpty then 0 else
  let r := adultRaw c i
  let cnt := match (jget r "elderlyCareDependantCount").getNat? with | .ok n => max 1 n | _ => 1
  min (pos (jnum (jget r "elderlyCareExpenses"))) (p.elderlyCareMax * Int.ofNat cnt)

/-- Direct per-adult dependent parent/grandparent counts (IRO ss. 30, 30A, Sch. 4) when `dependentAscendants` is not used. -/
def directParentAllowanceAdult (p : Params) (c : HouseholdLine) (i : Nat) : Int :=
  if !(ascendantsRaw c).isEmpty then 0 else
  let r := adultRaw c i
  let natOf (k : String) : Int := match (jget r k).getNat? with | .ok n => Int.ofNat n | _ => 0
  natOf "dependentParents60" * p.ascendant60OrScheme
    + natOf "dependentParents60Residing" * (2 * p.ascendant60OrScheme)
    + natOf "dependentParents55To59" * p.ascendant55To59
    + natOf "dependentParents55To59Residing" * (2 * p.ascendant55To59)

/-- The household's salaries tax for the year of `p`. -/
def compute (p : Params) (c : HouseholdLine) : Result :=
  let a1 : Adult := c.adults.headD {}
  let kids := childAllowance p c + disabledChildAllowance p c
  let gifts := if pos c.charitable ≥ p.donationMin then pos c.charitable else 0
  let pc := pos c.pensionContributions + qdapHousehold c
  let i1Raw := assessableIncome p c 0 a1
  let ed1 := min i1Raw (selfEducationDeduction c 0)
  let i1 := i1Raw
  let pd1 := personalDisabilityAllowance p c 0 + directParentAllowanceAdult p c 0
  let m1 := employeeRetirementDeductionBase p c 0 a1
  let hliHh := homeLoanInterestHousehold p c
  let drHh := domesticRentsHousehold p c
  let vhisHh := vhisHousehold c
  let resCap := residenceCeiling p c
  match (c.adults.drop 1).head? with
  | none =>
    let spa := singleParentAllowance p c 0
    let tvc1 := pc + qdapTvcAdultOwn c 0
    let hli1 := min (hliHh + homeLoanInterestAdult p c 0) resCap
    let dr1 := min (drHh + domesticRentsAdult p c 0) resCap
    let vh1 := vhisHh + vhisAdult c 0
    let care1 := elderlyCareDeduction p c + directElderlyCareAdult p c 0
    let d1 := ed1 + ownDed p i1Raw m1 tvc1 gifts + hli1 + dr1 + vh1 + care1
    { mode := .single, childTo := "adult 1",
      items := [assess p "adult 1" i1 d1 (p.basic + pd1 + kids + spa + siblingAllowance p c + disabledSiblingAllowance p c + ascendantAllowance p c + disabledAscendantAllowance p c)].filter (·.income > 0) }
  | some a2 =>
    let i2Raw := assessableIncome p c 1 a2
    let ed2 := min i2Raw (selfEducationDeduction c 1)
    let i2 := i2Raw
    let pd2 := personalDisabilityAllowance p c 1 + directParentAllowanceAdult p c 1
    let m2 := employeeRetirementDeductionBase p c 1 a2
    let (t1s, t2s) := share pc (i1 > 0) (i2 > 0)
    let t1 := t1s + qdapTvcAdultOwn c 0
    let t2 := t2s + qdapTvcAdultOwn c 1
    let (g1, g2) := share gifts (i1 > 0) (i2 > 0)
    let (hli1s, hli2s) := share hliHh (i1 > 0) (i2 > 0)
    let (dr1s, dr2s) := share drHh (i1 > 0) (i2 > 0)
    let (vh1s, vh2s) := share vhisHh (i1 > 0) (i2 > 0)
    let hli1 := min (hli1s + homeLoanInterestAdult p c 0) resCap
    let hli2 := min (hli2s + homeLoanInterestAdult p c 1) resCap
    let dr1 := min (dr1s + domesticRentsAdult p c 0) resCap
    let dr2 := min (dr2s + domesticRentsAdult p c 1) resCap
    let vh1 := vh1s + vhisAdult c 0
    let vh2 := vh2s + vhisAdult c 1
    let care1 := directElderlyCareAdult p c 0
    let care2 := directElderlyCareAdult p c 1
    let d1 := ed1 + ownDed p i1Raw m1 t1 g1 + hli1 + dr1 + vh1 + care1
    let d2 := ed2 + ownDed p i2Raw m2 t2 g2 + hli2 + dr2 + vh2 + care2
    if c.married then
      if i1 > 0 && i2 > 0 then
        let s1 := [assess p "adult 1" i1 d1 (p.basic + pd1 + kids), assess p "adult 2" i2 d2 (p.basic + pd2)]
        let s2 := [assess p "adult 1" i1 d1 (p.basic + pd1), assess p "adult 2" i2 d2 (p.basic + pd2 + kids)]
        let sep := if total s2 < total s1 then (s2, "adult 2") else (s1, "adult 1")
        let hliJ := min (hliHh + homeLoanInterestAdult p c 0 + homeLoanInterestAdult p c 1) resCap
        let drJ := min (drHh + domesticRentsAdult p c 0 + domesticRentsAdult p c 1) resCap
        let jd := ed1 + ed2 + min (pos m1) p.mpfMax + min (pos m2) p.mpfMax + min t1 p.tvcMax + min t2 p.tvcMax
          + hliJ + drJ + vh1 + vh2 + care1 + care2 + min (g1 + g2) ((i1Raw + i2Raw) * p.donationBp / BP)
        let j := assess p "adults 1 and 2 (joint assessment)" (i1 + i2) jd (p.married + kids + pd1 + pd2)
        let condA := sep.1.any fun a => a.deductions + a.allowances > a.income
        let condB := sep.1.all fun a => a.nci > 0
        if (condA || condB) && j.due < total sep.1 then { mode := .joint, childTo := "adults 1 and 2", items := [j] }
        else { mode := .separate, childTo := sep.2, items := sep.1 }
      else if i1 > 0 then
        let jd1 := ed1 + ownDed p i1Raw m1 (t1 + t2) (g1 + g2)
          + min (hliHh + homeLoanInterestAdult p c 0 + homeLoanInterestAdult p c 1) resCap
          + min (drHh + domesticRentsAdult p c 0 + domesticRentsAdult p c 1) resCap
          + vhisHh + vhisAdult c 0 + vhisAdult c 1 + care1 + care2
        { mode := .separate, childTo := "adult 1", items := [assess p "adult 1" i1 jd1 (zeroIncomeSpouseAllowance p c 1 + kids + pd1 + pd2 + disabledSpouseAllowance p c 1)] }
      else if i2 > 0 then
        let jd2 := ed2 + ownDed p i2Raw m2 (t1 + t2) (g1 + g2)
          + min (hliHh + homeLoanInterestAdult p c 0 + homeLoanInterestAdult p c 1) resCap
          + min (drHh + domesticRentsAdult p c 0 + domesticRentsAdult p c 1) resCap
          + vhisHh + vhisAdult c 0 + vhisAdult c 1 + care1 + care2
        { mode := .separate, childTo := "adult 2", items := [assess p "adult 2" i2 jd2 (zeroIncomeSpouseAllowance p c 0 + kids + pd1 + pd2 + disabledSpouseAllowance p c 0)] }
      else { mode := .separate, childTo := "", items := [] }
    else
      let s1 := [assess p "adult 1" i1 d1 (p.basic + pd1 + kids + singleParentAllowance p c 0), assess p "adult 2" i2 d2 (p.basic + pd2)]
      let s2 := [assess p "adult 1" i1 d1 (p.basic + pd1), assess p "adult 2" i2 d2 (p.basic + pd2 + kids + singleParentAllowance p c 1)]
      let sep := if total s2 < total s1 then (s2, "adult 2") else (s1, "adult 1")
      { mode := .separate, childTo := sep.2, items := sep.1.filter (·.income > 0) }

def Result.total (r : Result) : Int := Salaries.total r.items

/-- What the line does not compute for want of a household input (the same on every line). -/
def notModelled : List String :=
  ["deductions with no household input: outgoings and expenses (s. 12 (1) (a)), self-education (s. 12 (1) (e)), home loan interest (s. 26E), domestic rents (s. 26Y), elderly residential care (s. 26D), VHIS premiums (s. 26K), annuity premiums (s. 26O), assisted reproductive services (s. 26ZG)",
   "allowances with no household input: dependent parent and grandparent (ss. 30, 30A), dependent brother or sister (s. 30B), disabled dependant (s. 31A), personal disability (s. 28A)",
   "income from employment taken as wholly arising in Hong Kong (s. 8 (1A)); MPF mandatory contributions from wages / 12 a month"]

def assessedJson (a : Assessed) : Json :=
  Json.mkObj [("who", Json.str a.who), ("assessableIncome", toJson a.income), ("deductions", toJson a.deductions),
    ("netIncome", toJson a.netIncome), ("allowances", toJson a.allowances), ("netChargeableIncome", toJson a.nci),
    ("progressive", toJson a.progressive), ("standardRate", toJson a.standard),
    ("basis", Json.str (if a.standard < a.progressive then "standard" else "progressive")),
    ("taxBeforeReduction", toJson a.gross), ("reduction", toJson a.cut), ("tax", toJson a.due)]

/-- The PIT line of the year of `p` (the 1.x output fields, so `jsonIncomeTax` reads it; MPF is not a tax). -/
def line (p : Params) (_ : List String) (c : HouseholdLine) : Json :=
  let mandatoryBenefitKnown := c.adults.zipIdx.any (fun (a, i) => (mandatoryMpfBenefitExclusion p c i a).isSome)
  let p := if mandatoryBenefitKnown then
      { p with statute := p.statute ++ "; s. 8 (2) (cb): actual mandatory MPF accrued benefit received from approved trustee on supplied statutory living-person release ground; only the component already included in this adult's pension is excluded" }
    else p
  let recognisedRetirementKnown := c.adults.zipIdx.any (fun (_, i) => (recognisedRetirementEmployeeDeduction p c i).isSome)
  let p := if recognisedRetirementKnown then
      { p with statute := p.statute ++ "; s. 26G (1), (2), (3) (a), Sch. 3B: recognised occupational retirement employee payments, least of actual paid and independently established hypothetical employee MPF liability and annual ceiling; zero actual MPF, Part 4 overlap and generic TVC aggregate subset" }
    else p
  let actualMpfKnown := c.adults.zipIdx.any (fun (_, i) => (actualMpfEmployeePayments p c i).isSome)
  let p := if actualMpfKnown then
      { p with statute := p.statute ++ "; s. 26G (1), (2), (3) (b), Sch. 3B: actual mandatory employee MPF payments in this year less sums allowable under Part 4; per-person annual ceiling" }
    else p
  let hasElderlyCare := elderlyCareDeduction p c > 0
  let p := if hasElderlyCare then
      { p with statute := p.statute ++ s!"; s. 26D (1)-(5), Sch. 3C: actual net residential-care payments, annual per-person ceiling {p.elderlyCareMax}; selected sole-person Cap. 459 or 613 licence, Cap. 613 certificate, or actual Cap. 459 s. 3 (a), (b), (c) public, sole-medical-use or licensed or certificate-covered qualifying treatment or completed-treatment rehabilitation home subset (s. 26D (5) (a), (c), (e), (f)); ss. 30 (5), 30A (5), 31A (4) (b), (c)" }
    else p
  let hasAdoptiveGrandparent := (ascendantsRaw c).any (fun r => grandparentAdoptionRelationship r && ascendantEligible p c r)
  let p := if hasAdoptiveGrandparent then
      { p with statute := p.statute ++ "; ss. 2 (1) grandparent (b), 27 (3), 30A: actual adoptive-grandparent path with Hong Kong recognition of each required adoption; ordinary grandparent conditions retained" }
    else p
  let hasAdoptiveParent := (ascendantsRaw c).any (fun r =>
    jstr (jget r "relationship") == "adoptiveParent" && ascendantEligible p c r)
  let p := if hasAdoptiveParent then
      { p with statute := p.statute ++ "; ss. 2 (1), 27 (3), 30: actual taxpayer adoptive parent, adoption recognised by Hong Kong law; ordinary parent conditions retained" }
    else p
  let hasDisabledAscendant := disabledAscendantAllowance p c > 0
  let p := if hasDisabledAscendant then
      { p with statute := p.statute ++ s!"; s. 31A (1), (4) (b), (c), 33 (2), Sch. 4: distinct disabled parent/grandparent allowance {p.disabledDependant}, actual Scheme eligibility and separate DDA allocation; ordinary-allowance subset" }
    else p
  let hasAscendant := ascendantAllowance p c > 0
  let p := if hasAscendant then
      { p with statute := p.statute ++ s!"; ss. 30, 30A (1), (1A), (3), (3A), (4), (5), 33 (1A), Sch. 4: parent/grandparent allowance {p.ascendant55To59}/{p.ascendant60OrScheme}, actual sole eligible claimant and no DERC deduction; whole-year residence adds the same amount" }
    else p
  let hasDisabledSibling := disabledSiblingAllowance p c > 0
  let p := if hasDisabledSibling then
      { p with statute := p.statute ++ "; ss. 31A (1), (4) (e), 33 (2), Sch. 4: $75,000 per eligible allocated disabled sibling, distinct from own personal disability allowance" }
    else p
  let soleDisabledSiblingDeclared := (siblingsRaw c).any (fun r => jstr (jget (jget r "disabledAllocation") "reason") == "soleEligibleClaimant")
  let hasSoleDisabledSibling := hasDisabledSibling && (siblingsRaw c).any (fun r => siblingEligible c r && jflag r "governmentDisabilityAllowanceEligible" == some true && jstr (jget (jget r "disabledAllocation") "reason") == "soleEligibleClaimant" && singleEligibleClaimant (jget r "disabledAllocation") "eligibleDisabledDependantClaimantCount")
  let p := if hasSoleDisabledSibling then
      { p with statute := p.statute ++ "; s. 33: actual single eligible disabled-dependant claimant, no competing-claim finding required" }
    else p
  let hasSibling := siblingAllowance p c > 0
  let p := if hasSibling then
      { p with statute := p.statute ++ "; ss. 30B, 33 (1A), (3A), Sch. 4: $37,500 per qualifying blood sibling, actual competing-claim allocation; single-taxpayer subset" }
    else p
  let soleSiblingDeclared := (siblingsRaw c).any (fun r => jstr (jget (jget r "allocation") "reason") == "soleEligibleClaimant")
  let hasSoleSibling := (siblingsRaw c).any (fun r => siblingEligible c r && jstr (jget (jget r "allocation") "reason") == "soleEligibleClaimant")
  let p := if hasSoleSibling then
      { p with statute := p.statute.replace "actual competing-claim allocation" "actual sole eligible sibling-or-child claimant count (s. 33); no competing-claim finding required" }
    else p
  let extendedSiblingDeclared := (siblingsRaw c).any (fun r => ["stepSibling", "adoptedSibling", "naturalChildOfTaxpayerAdoptiveParent"].contains (jstr (jget r "relationship")))
  let hasExtendedSibling := (siblingsRaw c).any (fun r => siblingEligible c r && ["stepSibling", "adoptedSibling", "naturalChildOfTaxpayerAdoptiveParent"].contains (jstr (jget r "relationship")))
  let p := if hasExtendedSibling then
      { p with statute := p.statute.replace "qualifying blood sibling" "qualifying sibling; s. 30B (3) (b) (ii)-(iv), actual step/adoptive relationship and relevant Hong Kong adoption recognition" }
    else p
  let separatePersonalAssessment := c.married && c.adults.zipIdx.any (fun (_, i) => jflag (adultRaw c i) "personalAssessmentElectedSeparately" == some true)
  let p := if separatePersonalAssessment then
      { p with statute := p.statute ++ "; s. 29 (1) (b) (i) (B): separate personal assessment election excludes zero-salary-spouse married allowance route; Part 7 assessment not computed" }
    else p
  let hasDisabledSpouse := c.adults.zipIdx.any (fun (_, i) => disabledSpouseAllowance p c i > 0)
  let p := if hasDisabledSpouse then
      { p with statute := p.statute ++ "; s. 31A (1), (4) (a), Sch. 4: $75,000 disabled dependent spouse allowance with established s. 29 entitlement; cohabiting zero-salaries-income spouse subset" }
    else p
  let hasSelfEd := c.adults.zipIdx.any (fun (_, i) => selfEducationDeduction c i > 0)
  let p := if hasSelfEd then { p with statute := p.statute ++ "; s. 12 (1) (e), Sch. 3A: expenses of self-education" } else p
  let hasHli := homeLoanInterestHousehold p c > 0 || c.adults.zipIdx.any (fun (_, i) => homeLoanInterestAdult p c i > 0)
  let p := if hasHli then { p with statute := p.statute ++ "; s. 26E, Sch. 3D: home loan interest deduction" } else p
  let hasDomRent := domesticRentsHousehold p c > 0 || c.adults.zipIdx.any (fun (_, i) => domesticRentsAdult p c i > 0)
  let p := if hasDomRent then { p with statute := p.statute ++ "; ss. 26X-26Y, Sch. 3G: deduction for domestic rents" } else p
  let hasVhis := vhisHousehold c > 0 || c.adults.zipIdx.any (fun (_, i) => vhisAdult c i > 0)
  let p := if hasVhis then { p with statute := p.statute ++ "; s. 26K, Sch. 3E: qualifying VHIS premiums" } else p
  let hasQdap := qdapHousehold c > 0 || c.adults.zipIdx.any (fun (_, i) => qdapTvcAdultOwn c i > 0)
  let p := if hasQdap then { p with statute := p.statute ++ "; ss. 26O, 26U, Sch. 3F: qualifying deferred annuity premiums" } else p
  let hasDirectCare := c.adults.zipIdx.any (fun (_, i) => directElderlyCareAdult p c i > 0)
  let p := if hasDirectCare then { p with statute := p.statute ++ s!"; s. 26D, Sch. 3C: elderly residential care expenses (ceiling {p.elderlyCareMax})" } else p
  let hasDirectParents := c.adults.zipIdx.any (fun (_, i) => directParentAllowanceAdult p c i > 0)
  let p := if hasDirectParents then { p with statute := p.statute ++ "; ss. 30, 30A, Sch. 4: dependent parent/grandparent allowance" } else p
  let hasDisabledChild := disabledChildAllowance p c > 0
  let hasPersonalDisability := c.adults.zipIdx.any fun (_, i) => personalDisabilityAllowance p c i > 0
  let p := if hasPersonalDisability then
      { p with statute := p.statute ++ "; s. 28A, Sch. 4: personal disability allowance $75,000, relevant-year Government Disability Allowance Scheme eligibility" }
    else p
  let p := if hasDisabledChild then
      { p with statute := p.statute ++ "; s. 31A (1), (3), (4) (d), Sch. 4: $75,000 per Scheme-eligible child with child allowance, allocated to its child-allowance claimant" }
    else p
  let scope := if hasPersonalDisability then notModelled.map (fun s => s.replace ", personal disability (s. 28A)" "") else notModelled
  let scope := if hasDisabledChild then scope.map (fun s => s.replace "disabled dependant (s. 31A)" "other disabled dependants (s. 31A); child disability allowance applies only where child-allowance entitlement and selection are established") else scope
  let scope := if childDisabilityUnpriced p c &&
      c.children.zipIdx.any (fun (ch, i) => childEligible c i ch.age && jflag (childRaw c i) "governmentDisabilityAllowanceEligible" == some true) then
      scope ++ ["IRO ss. 31 (2), (3), (5), 31A: child-allowance selection or non-spousal/separated apportionment not established; additional disability allowance not computed"]
    else scope
  let scope := if separatePersonalAssessment then scope ++ ["IRO s. 41 (1): separate personal assessment election declared; full Part 7 assessment not computed; salaries-tax married allowance condition applied only to zero-income-spouse route"] else scope
  let scope := if hasDisabledSpouse then scope.map (fun s => s.replace "disabled dependant (s. 31A)" "other disabled dependants (s. 31A); joint nominated-spouse and separated-spouse disability scope not computed") else scope
  let scope := if hasSibling then scope.map (fun s => s.replace "dependent brother or sister (s. 30B)" "other dependent sibling/claimant situations (ss. 30B, 33)") else scope
  let scope := if !(siblingsRaw c).isEmpty then scope ++ ["IRO ss. 30B, 33: only unique blood-sibling records with qualifying care and actual Commissioner-satisfied sibling/child allocation to the single taxpayer are computed; other claimant situations/relationships/households remain unpriced"] else scope
  let scope := if hasDisabledSibling then scope.map (fun s => s.replace "disabled dependant (s. 31A)" "other disabled dependants (s. 31A); sibling DDA requires its separate actual allocation") else scope
  let scope := if (siblingsRaw c).any (fun r => jflag r "governmentDisabilityAllowanceEligible" == some true) then scope ++ ["IRO ss. 31A, 33: Scheme status alone does not establish sibling entitlement or the allocation of disabled-dependant allowance; unresolved cases remain unpriced"] else scope
  let scope := if soleSiblingDeclared then scope.map (fun s => s.replace "actual Commissioner-satisfied sibling/child allocation" "actual Commissioner-satisfied competing allocation or established single eligible sibling-or-child claimant count") ++ ["IRO s. 33: actual eligible-person count includes this taxpayer and every other eligible sibling/child claimant for this relative/year; unknown or multiple claimants are not inferred as single"] else scope
  let scope := if soleDisabledSiblingDeclared then scope ++ ["IRO ss. 31A, 33: separate actual DDA eligible-person count includes every qualifying relationship/claimant; a single sibling claimant does not establish a single DDA claimant"] else scope
  let scope := if extendedSiblingDeclared then scope.map (fun s => s.replace "unique blood-sibling records" "unique taxpayer sibling records (blood/step/adoptive), with relevant Hong Kong adoption recognition") ++ ["IRO s. 30B (3) (b): adopted sibling or natural child of taxpayer's adoptive parent requires actual relevant Hong Kong adoption recognition; spouse/deceased-spouse relationships and unresolved adoption status remain unpriced"] else scope
  let scope := if !(ascendantsRaw c).isEmpty then scope.map (fun s => s.replace "dependent parent and grandparent (ss. 30, 30A)" "dependent parent/grandparent beyond the supplied limited subset (ss. 30, 30A)") ++ ["IRO ss. 30, 30A, 33: actual qualifying-time ordinary residence/age/Scheme facts, year-wide no-60/no-Scheme evidence for the lower band, maintenance, no DERC deduction across persons and sole eligible parent-or-grandparent claimant count required; spouse/adoptive/other household/allocation situations and ascendant DDA remain unpriced"] else scope
  let scope := if !(siblingsRaw c).isEmpty then scope ++ ["IRO ss. 31A (2), 33 (1A) (b), (2): actual granted child-allowance apportionment conflicts with ordinary sibling allowance; competing sibling DDA needs actual no such grant across all persons and a consistent multiple-person finding; unknown/apportioned cases remain unpriced"] else scope
  let adoptiveGrandparentDeclared := (ascendantsRaw c).any (fun r =>
    ["naturalParentOfTaxpayerAdoptiveParent", "adoptiveParentOfTaxpayerNaturalParent", "adoptiveParentOfTaxpayerAdoptiveParent", "adoptiveParentOfTaxpayerStepParent"].contains (jstr (jget r "relationship")))
  let scope := if adoptiveGrandparentDeclared then scope.map (fun s => s.replace "spouse/adoptive/other household/allocation situations" "spouse/other relationship/household/allocation situations") ++ ["IRO ss. 2 (1), 27 (3), 30A: each adopted-grandparent path requires the actual taxpayer or parent adoption recognition for that link; one adoption does not establish the other; broad or unresolved grandparent lineage and other relations remain unpriced"] else scope
  let adoptiveParentDeclared := (ascendantsRaw c).any (fun r => jstr (jget r "relationship") == "adoptiveParent")
  let scope := if adoptiveParentDeclared then scope.map (fun s => s.replace "spouse/adoptive/other household/allocation situations" "spouse/other relationship/household/allocation situations") ++ ["IRO ss. 2 (1), 27 (3), 30: adoptive parent must have adopted this taxpayer with actual Hong Kong legal recognition; unresolved recognition or grandparent lineage and other relations remain unpriced"] else scope
  let ddaAscendantDeclared := (ascendantsRaw c).any (fun r => jget r "disabledAllocation" != Json.null)
  let scope := if ddaAscendantDeclared then scope.map (fun s => s.replace "and ascendant DDA remain unpriced" "and ascendant DDA beyond the supplied allocated ordinary-allowance subset remain unpriced") ++ ["IRO ss. 31A, 33: parent/grandparent DDA needs separate actual eligible-person allocation across all relationships; multiple-claim findings require actual no granted child-allowance apportionment for the same dependant; ordinary parent allocation alone is insufficient; the alternative s. 26D elderly-care-expense route remains unpriced"] else scope
  let careDeclared := (ascendantsRaw c).any (fun r => jget r "elderlyResidentialCare" != Json.null)
  let scope := if careDeclared then scope ++ ["IRO s. 26D: only supplied actual net care fees, Hong Kong Cap. 459 or 613 licence or actual Cap. 613 certificate in force, or actual Cap. 459 s. 3 (a) maintenance/control or s. 3 (b) sole medical use and treatment need, with resident-care population throughout care, or licensed or certificate-covered Cap. 566 voluntary treatment with supplied dangerous-drug withdrawal-state facts or completed-treatment rehabilitation, same-place accommodation and at least four qualifying residents, selected sole eligible taxpayer, no prior grants and consistent year-age/Scheme facts priced; medical/private expenses, other home licences/exemptions, foreign homes, prior grants, competing claims, other households and Part 7 remain unpriced; positive selected care deduction excludes the same person's ordinary parent/grandparent allowance"] else scope
  let scope := if hasElderlyCare then scope.map (fun s => ((s.replace "elderly residential care (s. 26D)" "elderly residential care beyond the supplied selected sole-person subset (s. 26D)").replace "alternative s. 26D elderly-care-expense route remains unpriced" "alternative s. 26D route is priced only for the supplied selected sole-person care-payment subset").replace "supplied allocated ordinary-allowance subset" "supplied allocated ordinary-allowance or selected care-payment subset") else scope
  let p := if hasElderlyCare then { p with statute := p.statute.replace "ordinary-allowance subset" "ordinary-allowance or selected care-payment subset" } else p
  let scope := if actualMpfKnown then scope.map (fun s => s.replace
      "MPF mandatory contributions from wages / 12 a month"
      "actual supplied mandatory employee MPF payments in the assessment year less Part 4 overlap; adults without valid actual records retain the annual wage estimate, not a verified payment") else scope
  let scope := scope ++ (c.adults.zipIdx.filterMap fun (_, i) =>
    if jget (adultRaw c i) "mandatoryMpfEmployeePayments" != Json.null && (actualMpfEmployeePayments p c i).isNone then
      some s!"IRO s. 26G adult {i + 1}: actual mandatory employee MPF payment record has missing, inconsistent or non-integer year/amount/Part 4 overlap; annual wage estimate retained, actual paid deduction not verified"
    else none)
  let scope := scope ++ (c.adults.zipIdx.filterMap fun (_, i) =>
    if jget (adultRaw c i) "recognisedOccupationalRetirementEmployeePayments" == Json.null then none
    else match recognisedRetirementEmployeeDeduction p c i with
      | some deduction => some s!"IRO s. 26G adult {i + 1}: recognised occupational retirement deduction {deduction} uses actual supplied payments and separately established hypothetical annual employee MPF liability; monthly employment liability is not computed; actual MPF/Part 4 overlap/generic TVC aggregate are zero"
      | none => some s!"IRO s. 26G adult {i + 1}: recognised occupational retirement employee record is unpriced: current year, nonnegative integer payments/liability, actual scheme MPF exemption, known zero actual employee MPF payments, zero Part 4 overlap and zero generic TVC aggregate are required; existing payment convention retained; mixed allocation not computed")
  let scope := scope ++ (c.adults.zipIdx.filterMap fun (a, i) =>
    if jget (adultRaw c i) "mpfMandatoryAccruedBenefitReceipt" == Json.null then none
    else match mandatoryMpfBenefitExclusion p c i a with
      | some excluded => some s!"IRO s. 8 (2) (cb) adult {i + 1}: mandatory MPF received-benefit component {excluded} already included in pension is excluded; approved-trustee, mandatory attribution and statutory release-ground facts supplied; remaining ordinary pension/wages stay assessable; death/estate and voluntary benefits not computed"
      | none => some s!"IRO s. 8 (2) (cb) adult {i + 1}: mandatory-benefit record is unpriced: current year, actual approved MPF trustee, supplied living-person statutory release ground and nonnegative integer received/included component within this adult's pension are required; ordinary wages/pension remain assessable; no general pension exemption inferred")
  let r := compute p c
  let mpf := (c.adults.zipIdx.map fun (a, i) => toJson (mpfEmployeeAmountPaid p c i a)).toArray
  Json.mkObj [("id", Json.str c.id), ("country", Json.str "CN-HK"), ("currency", Json.str "HKD"),
    ("incomeTax", toJson r.total), ("surtaxes", Json.mkObj []), ("localIncomeTax", toJson (0 : Int)),
    ("employeeSocial", toJson (0 : Int)), ("benefits", toJson (0 : Int)),
    ("detail", Json.mkObj [("tax", Json.str "Salaries tax"), ("yearOfAssessment", Json.str p.ya),
      ("assessment", Json.str r.mode.label), ("childAllowancesClaimedBy", Json.str r.childTo),
      ("mpfMandatoryContributions", Json.arr mpf), ("assessments", Json.arr (r.items.map assessedJson).toArray),
      ("statute", Json.str p.statute),
      ("note", Json.str "MPF contributions (Cap. 485) are paid to private trustees, not a tax: deducted under s. 26G, not charged; interest, dividends and capital gains of individuals are not chargeable to salaries tax")]),
    ("unsupported", Json.arr (scope.map Json.str).toArray)]

/-- The PIT line's charges (`GlobalModel.pitCharges`): one per assessment; a line with no assessable income books one
charge of 0; a line that is not a salaries-tax line books nothing. -/
def chargeOf (st : String) (a : Json) : Charge :=
  { oecd := .pit, tax := "Salaries tax", event := jstr (jget a "who"),
    base := jnum (jget a "assessableIncome"),
    relieved := if jstr (jget a "basis") == "standard" then jnum (jget a "netIncome") else jnum (jget a "netChargeableIncome"),
    gross := jnum (jget a "taxBeforeReduction"), credit := jnum (jget a "reduction"),
    due := jnum (jget a "taxBeforeReduction") - jnum (jget a "reduction"), statute := st }

def zeroCharge (st : String) : Charge :=
  { oecd := .pit, tax := "Salaries tax", event := "year", base := 0, relieved := 0, gross := 0, due := 0, statute := st }

def chargesOf (d : Json) : List Charge :=
  let st := jstr (jget d "statute")
  match jget d "assessments" with
  | .arr a => if a.isEmpty then [zeroCharge st] else a.toList.map (chargeOf st)
  | _ => [zeroCharge st]

def charges (j : Json) : List Charge :=
  match jget j "detail" with
  | .obj kvs => chargesOf (Json.obj kvs)
  | _ => []
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem chargesOf_wf (d : Json) : ∀ c ∈ chargesOf d, c.WF := by
  intro c hc
  unfold chargesOf at hc
  split at hc
  · split at hc
    · simp only [List.mem_singleton] at hc; subst hc; simp [Charge.WF, zeroCharge]
    · simp only [List.mem_map] at hc
      obtain ⟨a, _, rfl⟩ := hc
      simp [Charge.WF, chargeOf]
  · simp only [List.mem_singleton] at hc; subst hc; simp [Charge.WF, zeroCharge]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every salaries-tax charge satisfies the master equation (`due = gross - credit`). -/
theorem charges_wf (j : Json) : ∀ c ∈ charges j, c.WF := by
  intro c hc
  unfold charges at hc
  split at hc
  · exact chargesOf_wf _ c hc
  · simp at hc

/-- Inputs this year's salaries tax does not compute, listed on the line (a missing fact is never charged as 0). -/
def notes (p : Params) (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  let c := g.household
  let pre := s!"CN-HK salaries tax {p.ya}: "
  (c.children.zipIdx.filterMap fun (ch, i) => if childUnknown c i ch.age then
      some (pre ++ s!"child {i + 1} (age {ch.age}): full-time education or disability not given (IRO s. 31 (1) (b), (c)): child allowance not granted") else none)
  ++ (c.children.zipIdx.filterMap fun (ch, i) => if !c.married && childEligible c i ch.age && careUnpriced c i then
      some (pre ++ s!"child {i + 1}: sole/predominant care and caregiver not fully given, or care is part-year (IRO s. 32); single-parent allowance not computed for this child; Commissioner apportionment not inferred") else none)
  ++ (if c.married && (c.adults.zipIdx.any fun (_, i) => jflag (adultRaw c i) "livedApartFromSpouseThroughoutYear" == some true) then
      [pre ++ "married and explicit living-apart-throughout-year fact given: separated-spouse allowances and single-parent entitlement (IRO ss. 29, 32) not computed"] else [])
  ++ (if c.married && c.adults.length < 2 then [pre ++ "married with one adult: the spouse's income is not given (IRO s. 29 (1) (b)): married person's allowance not granted"] else [])
  ++ (g.incomes.zipIdx.filterMap fun (i, k) => if [IncomeKind.wages, IncomeKind.pension, IncomeKind.selfEmployment].contains i.kind then
      some (pre ++ s!"income {k + 1} ({i.kind.name}): salaries tax, profits tax and personal assessment are computed on the household's adults only: not computed") else none)

/-! ## Guards: IRD "2026-27 Budget - Tax Measures", Examples (www.ird.gov.hk/eng/pdf/2026/example2627.pdf), the
2025/26 columns; GovHK "Tax Rates of Salaries Tax & Personal Assessment" (standard rate zone, 2024/25 & 2025/26). -/

-- Example 1: income 380,000, basic 132,000: NCI 248,000, tax 24,160, less the 2025/26 reduction 3,000: 21,160
-- provenance: official-example (cited, unverified)
#guard (assess p25 "x" 380000 0 132000).nci == 248000
#guard (assess p25 "x" 380000 0 132000).gross == 24160
#guard (assess p25 "x" 380000 0 132000).due == 21160
-- Example 2: 500,000 less TVC 60,000; basic + single parent + child 394,000: NCI 46,000, tax 920, reduced to 0
-- provenance: official-example (cited, unverified)
#guard (assess p25 "x" 500000 60000 394000).nci == 46000
#guard (assess p25 "x" 500000 60000 394000).gross == 920
#guard (assess p25 "x" 500000 60000 394000).due == 0
-- Example 3 (joint): 920,000 less VHIS + domestic rents 128,000; MPA + child + additional child + 2 x 75,000 = 674,000
-- provenance: official-example (cited, unverified)
#guard (assess p25 "x" 920000 128000 674000).nci == 118000
#guard (assess p25 "x" 920000 128000 674000).gross == 5800
#guard (assess p25 "x" 920000 128000 674000).due == 2800
-- Example 4 (standard rate): 5,300,000 less 200,000; MPA 264,000: progressive 804,120, two-tiered standard 766,000
-- provenance: official-example (cited, unverified)
#guard (assess p25 "x" 5300000 200000 264000).progressive == 804120
#guard (assess p25 "x" 5300000 200000 264000).standard == 766000
#guard (assess p25 "x" 5300000 200000 264000).due == 763000
-- Example 5 (separate assessment before personal assessment): Mr Chan 2,080, Mrs Chan 960
-- provenance: official-example (cited, unverified)
#guard (assess p25 "x" 335000 60000 207000).gross == 2080
#guard (assess p25 "x" 180000 0 132000).gross == 960
-- standard rate zone 2025/26: single 2,022,000 and married + 2 children 5,708,000: both taxes equal there
#guard (assess p25 "x" 2022000 0 132000).progressive == 303300
#guard (assess p25 "x" 2022000 0 132000).standard == 303300
#guard (assess p25 "x" 5708000 0 524000).progressive == 863280
#guard (assess p25 "x" 5708000 0 524000).standard == 863280
#guard (assess p25 "x" 2122000 0 132000).gross == 318300
#guard (assess p25 "x" 2122000 0 132000).progressive == 320300
-- MPF (Cap. 485): none below $7,100 a month, 5 %, at most $1,500 a month; none from 65 or under 18
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mpfMandatory 40 85199 == 0
#guard mpfMandatory 40 85200 == 4260
#guard mpfMandatory 40 400000 == 18000
#guard mpfMandatory 65 400000 == 0
#guard mpfMandatory 17 400000 == 0

-- households (an employee of 65 or over pays no MPF, as in the IRD examples)
def hEx1 : HouseholdLine := { id := "a", adults := [{ age := 66, wages := 380000 }] }
def hEx1m : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 380000 }] }
def hEx2 : HouseholdLine := { id := "a", adults := [{ age := 66, wages := 500000 }], children := [{ age := 3 }], pensionContributions := 60000, raw := Json.mkObj [("children", Json.arr #[Json.mkObj [("care", Json.str "soleThroughoutYear"), ("caregiverAdult", toJson (0 : Nat))]])] }
def hJoint : HouseholdLine := { id := "a", married := true, adults := [{ age := 66, wages := 800000 }, { age := 66, wages := 50000 }] }
def hSep : HouseholdLine := { id := "a", married := true, adults := [{ age := 66, wages := 400000 }, { age := 66, wages := 400000 }] }
def hOne : HouseholdLine := { id := "a", married := true, adults := [{ age := 66, wages := 600000 }, { age := 66 }] }
def hBirth : HouseholdLine := { id := "a", married := true, adults := [{ age := 66, wages := 1000000 }, { age := 66 }], children := [{ age := 0 }] }
def hNext : HouseholdLine := { id := "a", married := true, adults := [{ age := 66, wages := 1000000 }, { age := 66 }], children := [{ age := 1 }] }
def h19 : HouseholdLine := { id := "a", adults := [{ age := 66, wages := 500000 }], children := [{ age := 19 }] }
def h19s : HouseholdLine := { h19 with raw := Json.mkObj [("children", Json.arr #[Json.mkObj [("age", toJson (19 : Nat)), ("student", Json.bool true), ("care", Json.str "soleThroughoutYear"), ("caregiverAdult", toJson (0 : Nat))]])] }
def hNone : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 100000 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p25 hEx1).total == 21160
-- MPF 18,000 deducted: NCI 230,000, 21,100 less 3,000
#guard (compute p25 hEx1m).total == 18100
#guard (compute p25 hEx2).total == 0
#guard ((compute p25 hEx2).items.map (·.gross)) == [920]
-- joint (Mrs' allowance exceeds her income, s. 10 (2) (a)): 850,000 - 264,000 = 586,000: 81,620 - 3,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p25 hJoint).mode == .joint
#guard (compute p25 hJoint).total == 78620
-- separate: 2 x (27,560 - 3,000)
#guard (compute p25 hSep).mode == .separate
#guard (compute p25 hSep).total == 49120
-- one spouse with income: married person's allowance (s. 29 (1) (b) (i)): NCI 336,000: 39,120 - 3,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p25 hOne).total == 36120
-- year of birth (s. 31 (1A)): 264,000 + 2 x 130,000: NCI 476,000: 62,920 - 3,000; the next year nothing more in 2025/26
#guard (compute p25 hBirth).total == 59920
#guard (compute p25 hNext).total == 82020
-- a child of 19: no allowance unless in full-time education (s. 31 (1) (b))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (compute p25 h19).total == 41560
#guard (compute p25 h19s).total == 1600
#guard (compute p25 hNone).total == 0
-- the line and its charges
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges (line p25 [] hEx1)).map (·.due) == [21160]
#guard (charges (line p25 [] hEx1)).map (·.credit) == [3000]
#guard (charges (line p25 [] hJoint)).map (·.event) == ["adults 1 and 2 (joint assessment)"]
#guard (charges (line p25 [] hNone)).map (·.due) == [0]
#guard (charges (line p25 [] hNone)).length == 1
#guard (charges Json.null).isEmpty
#guard jsonIncomeTax (line p25 [] hSep) == 49120

-- O3C literal pins: begin
-- provenance: statute (IRO s. 31 (1) (a)-(c): child under 18, or 18-24 in full-time education)
def o3cStud : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 100000 }], children := [{ age := 25 }], raw := Json.mkObj [("children", Json.arr #[Json.mkObj [("student", Json.bool false)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard childEligible hNone 0 17 && !childEligible hNone 0 18
#guard childEligible h19s 0 24 && !childEligible h19s 0 25
#guard childUnknown hNone 0 18 && !childUnknown hNone 0 17
#guard !childUnknown o3cStud 0 24 && childUnknown o3cStud 0 25
-- provenance: statute (IRO s. 30B (1), (3): sibling under 18, 18-24 in full-time education, or 18+ incapacitated)
def o3cSib (age : Nat) (ft inc : Bool) : Json := Json.mkObj [("personKey", Json.str "s1"), ("relationship", Json.str "fullBloodSibling"), ("care", Json.str "sole"), ("unmarriedAtCare", Json.bool true), ("ageAtCare", toJson age), ("fullTimeEducationAtCare", Json.bool ft), ("incapacitatedForWorkAtCare", Json.bool inc), ("allocation", Json.mkObj [("selectedAllowance", Json.str "sibling"), ("selectedClaimant", Json.str "adult1"), ("reason", Json.str "siblingAndChildClaims"), ("commissionerSatisfiedAgreement", Json.bool true)])]
def o3cSibE (age : Nat) (ft inc : Bool) : Bool :=
  siblingEligible { id := "a", adults := [{ age := 40, wages := 400000 }], raw := Json.mkObj [("dependentSiblings", Json.arr #[o3cSib age ft inc])] } (o3cSib age ft inc)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard o3cSibE 17 false false && !o3cSibE 18 false false
#guard o3cSibE 24 true false && !o3cSibE 25 true false
#guard o3cSibE 18 false true
-- provenance: statute (IRO ss. 30/30A (4): maintained if "not less than $12,000" paid, or resided continuously at least 6 months)
#guard ascendantMaintained (Json.mkObj [("monetaryMaintenancePaidDuringYear", toJson (12000 : Nat))])
#guard !ascendantMaintained (Json.mkObj [("monetaryMaintenancePaidDuringYear", toJson (11999 : Nat))])
#guard ascendantMaintained (Json.mkObj [("continuousResidenceMonthsWithoutFullConsideration", toJson (6 : Nat))])
#guard !ascendantMaintained (Json.mkObj [("continuousResidenceMonthsWithoutFullConsideration", toJson (5 : Nat))])
#guard ascendantMaintained (Json.mkObj [("continuousResidenceMonthsWithoutFullConsideration", toJson (12 : Nat))])
#guard !ascendantMaintained (Json.mkObj [("continuousResidenceMonthsWithoutFullConsideration", toJson (13 : Nat))])
-- O3C literal pins: end

end CnhkGlobal.Salaries
