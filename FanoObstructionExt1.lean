/-!
# Formal Verification Extension Part 1:
# Origin-Exclusion Polynomial, Boolean Connective Expansion, and Valid Shift Count
# Accompanying: "Multiplicity Dilution, Parseval Concentration, and
# Differential-Integral Obstructions for NP via Fano Product Spaces"
-/

namespace FanoObstructionsExt1

/-- A 3-bit vector in F_2^3 represented as a triple of Booleans. -/
abbrev Vec3 := Bool × Bool × Bool

/-- Bitwise XOR on Vec3. -/
def xor3 (a b : Vec3) : Vec3 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

/-- The 7 non-zero elements of the Fano gadget F = F_2^3 \ {0}. -/
def fanoGadget : List Vec3 :=
  [ (true, false, false),
    (false, true, false),
    (false, false, true),
    (true, true, false),
    (true, false, true),
    (false, true, true),
    (true, true, true) ]

/-- All 8 elements of F_2^3. -/
def allVec3 : List Vec3 :=
  (false, false, false) :: fanoGadget

/--
**1. Theorem 2 Core (Origin-Exclusion Polynomial P_Fano):**
P_Fano(x) = (1 + x₁)(1 + x₂)(1 + x₃) mod 2 evaluates to false (0) on all 7 points
of the Fano gadget F, and evaluates to true (1) exclusively at the origin (0,0,0).
-/
def pFano (x : Vec3) : Bool :=
  (!x.1) && (!x.2.1) && (!x.2.2)

theorem fano_origin_exclusion_on_gadget :
    ∀ x ∈ fanoGadget, pFano x = false := by
  decide

theorem fano_origin_exclusion_unique :
    ∀ x ∈ allVec3, pFano x = true ↔ x = (false, false, false) := by
  decide

/--
**2. Remark 3.1 Core (Multilinear Expansion of Any 2-Input Boolean Connective):**
Representing any 2-input Boolean gate by its 4 truth-table outputs (b00, b10, b01, b11),
the multilinear polynomial c₀ + c₁·A + c₂·B + c₃·(A ∧ B) reproduces all 4 entries over Int
with coefficients bounded by |c₀|, |c₁|, |c₂| ≤ 1 and |c₃| ≤ 2 (achieved at ±2 by XOR/XNOR).
-/
def bitToInt (b : Bool) : Int := if b then 1 else 0

def evalGate (b00 b10 b01 b11 A B : Bool) : Bool :=
  match A, B with
  | false, false => b00
  | true,  false => b10
  | false, true  => b01
  | true,  true  => b11

theorem boolean_gate_multilinear_expansion :
    ∀ b00 b10 b01 b11 : Bool,
      let c₀ := bitToInt b00
      let c₁ := bitToInt b10 - bitToInt b00
      let c₂ := bitToInt b01 - bitToInt b00
      let c₃ := bitToInt b11 - bitToInt b10 - bitToInt b01 + bitToInt b00
      (∀ A B : Bool,
        bitToInt (evalGate b00 b10 b01 b11 A B) =
          c₀ + c₁ * bitToInt A + c₂ * bitToInt B + c₃ * bitToInt (A && B)) ∧
      (Int.natAbs c₀ ≤ 1 ∧ Int.natAbs c₁ ≤ 1 ∧ Int.natAbs c₂ ≤ 1 ∧ Int.natAbs c₃ ≤ 2) := by
  decide

/--
**3. Theorem 4 Core (Valid Shift Count |F ∩ (F ⊕ x)| = 6):**
For every x ∈ F, there are exactly 6 shifts v ∈ F such that x ⊕ v ∈ F
(yielding 6^M valid shifts across M gadgets).
-/
def validShiftCount (x : Vec3) : Nat :=
  (fanoGadget.filter (fun v => fanoGadget.contains (xor3 x v))).length

theorem fano_valid_shift_count :
    ∀ x ∈ fanoGadget, validShiftCount x = 6 := by
  decide

end FanoObstructionsExt1