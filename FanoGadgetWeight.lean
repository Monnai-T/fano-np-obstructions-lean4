/-!
# Formal Verification Extension Part 2:
# Gadget Weight Subadditivity and Reverse Triangle Inequality over (F_2^3)^M
# Accompanying: "Multiplicity Dilution, Parseval Concentration, and
# Differential-Integral Obstructions for NP via Fano Product Spaces"
-/

namespace FanoGadgetWeight

/-- A 3-bit vector in F_2^3 represented as a triple of Booleans. -/
abbrev Vec3 := Bool × Bool × Bool

/-- Zero vector (0,0,0) in F_2^3. -/
def zero3 : Vec3 := (false, false, false)

/-- Bitwise XOR on Vec3. -/
def xor3 (a b : Vec3) : Vec3 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

/-- Local gadget indicator: 1 if v ≠ (0,0,0), 0 otherwise. -/
def isNonZero3 (v : Vec3) : Nat :=
  if v == zero3 then 0 else 1

/-- Gadget weight wt_g(δ) over an M-tuple of 3-bit blocks (`List Vec3`). -/
def gadgetWeight : List Vec3 → Nat
  | [] => 0
  | v :: vs => isNonZero3 v + gadgetWeight vs

/-- Componentwise XOR on M-gadget masks (`List Vec3`). -/
def xorGadgetList : List Vec3 → List Vec3 → List Vec3
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor3 a b :: xorGadgetList as bs

/--
**Local Subadditivity on a Single Gadget:**
For any a, b ∈ F_2^3, isNonZero3 (a ⊕ b) ≤ isNonZero3 a + isNonZero3 b.
-/
theorem local_gadget_subadditivity (a b : Vec3) :
    isNonZero3 (xor3 a b) ≤ isNonZero3 a + isNonZero3 b := by
  cases a with
  | mk a1 a23 =>
    cases a23 with
    | mk a2 a3 =>
      cases b with
      | mk b1 b23 =>
        cases b23 with
        | mk b2 b3 =>
          cases a1 <;> cases a2 <;> cases a3 <;>
          cases b1 <;> cases b2 <;> cases b3 <;> decide

/--
**Local Reverse Triangle Inequality on a Single Gadget:**
For any a, b ∈ F_2^3, isNonZero3 a ≤ isNonZero3 (a ⊕ b) + isNonZero3 b.
-/
theorem local_gadget_triangle (a b : Vec3) :
    isNonZero3 a ≤ isNonZero3 (xor3 a b) + isNonZero3 b := by
  cases a with
  | mk a1 a23 =>
    cases a23 with
    | mk a2 a3 =>
      cases b with
      | mk b1 b23 =>
        cases b23 with
        | mk b2 b3 =>
          cases a1 <;> cases a2 <;> cases a3 <;>
          cases b1 <;> cases b2 <;> cases b3 <;> decide

/--
**Global Subadditivity over M Gadgets:**
For any two global masks δ, ω ∈ (F_2^3)^M of equal length,
wt_g(δ ⊕ ω) ≤ wt_g(δ) + wt_g(ω).
-/
theorem gadget_weight_subadditivity (δ ω : List Vec3) (h : ω.length = δ.length) :
    gadgetWeight (xorGadgetList δ ω) ≤ gadgetWeight δ + gadgetWeight ω := by
  induction δ generalizing ω with
  | nil =>
    simp [xorGadgetList, gadgetWeight]
  | cons d ds ih =>
    cases ω with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [xorGadgetList, gadgetWeight]
      have h_loc := local_gadget_subadditivity d w
      have h_rec := ih ws h
      omega

/--
**Lemma 3.1 & Corollary 1 Core (Gadget Weight Reverse Triangle Inequality):**
For any global parity mask δ and frequency mask ω of equal length M,
wt_g(δ) ≤ wt_g(δ ⊕ ω) + wt_g(ω), equivalently wt_g(δ ⊕ ω) ≥ wt_g(δ) - wt_g(ω).
In particular, if wt_g(δ) ≥ D and wt_g(ω) < D / 2, then wt_g(δ ⊕ ω) ≥ D - wt_g(ω).
-/
theorem gadget_weight_triangle_inequality (δ ω : List Vec3) (h : ω.length = δ.length) :
    gadgetWeight δ ≤ gadgetWeight (xorGadgetList δ ω) + gadgetWeight ω := by
  induction δ generalizing ω with
  | nil =>
    simp [xorGadgetList, gadgetWeight]
  | cons d ds ih =>
    cases ω with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [xorGadgetList, gadgetWeight]
      have h_loc := local_gadget_triangle d w
      have h_rec := ih ws h
      omega

theorem gadget_weight_lower_bound (δ ω : List Vec3) (D : Nat)
    (h : ω.length = δ.length) (hD : D ≤ gadgetWeight δ) :
    D - gadgetWeight ω ≤ gadgetWeight (xorGadgetList δ ω) := by
  have h_tri := gadget_weight_triangle_inequality δ ω h
  omega

end FanoGadgetWeight