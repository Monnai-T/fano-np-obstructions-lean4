/-!
# Formal Verification Extension Part 3:
# Global Product Character Sum ∑_{x ∈ F^M} (-1)^⟨δ, x⟩ = (-1)^{wt_g(δ)}
# Accompanying: "Multiplicity Dilution, Parseval Concentration, and
# Differential-Integral Obstructions for NP via Fano Product Spaces"
-/

namespace FanoProductCharacter

/-- A 3-bit vector in F_2^3 represented as a triple of Booleans. -/
abbrev Vec3 := Bool × Bool × Bool

/-- Zero vector (0,0,0) in F_2^3. -/
def zero3 : Vec3 := (false, false, false)

/-- Inner product modulo 2 on Vec3. -/
def inner3 (a b : Vec3) : Bool :=
  xor (a.1 && b.1) (xor (a.2.1 && b.2.1) (a.2.2 && b.2.2))

/-- Character sign (-1)^b mapped to Int (+1 or -1). -/
def charSign (b : Bool) : Int :=
  if b then -1 else 1

/-- Local gadget indicator: 1 if v ≠ (0,0,0), 0 otherwise. -/
def isNonZero3 (v : Vec3) : Nat :=
  if v == zero3 then 0 else 1

/-- Gadget weight wt_g(δ) over an M-tuple of 3-bit blocks. -/
def gadgetWeight : List Vec3 → Nat
  | [] => 0
  | v :: vs => isNonZero3 v + gadgetWeight vs

/-- Global inner product modulo 2 over M gadgets. -/
def innerGlobal : List Vec3 → List Vec3 → Bool
  | [], _ => false
  | _, [] => false
  | d :: ds, x :: xs => xor (inner3 d x) (innerGlobal ds xs)

/-- The 7 non-zero elements of the Fano gadget F = F_2^3 \ {0}. -/
def fanoGadget : List Vec3 :=
  [ (true, false, false),
    (false, true, false),
    (false, false, true),
    (true, true, false),
    (true, false, true),
    (false, true, true),
    (true, true, true) ]

/-- The M-fold Fano product space I = F^M of cardinality 7^M. -/
def fanoSpace : Nat → List (List Vec3)
  | 0 => [[]]
  | M + 1 =>
    fanoGadget.flatMap (fun x0 =>
      (fanoSpace M).map (fun xs => x0 :: xs))

/-- Cardinality |F^M| = 7^M verified by induction on M. -/
theorem fanoSpace_length (M : Nat) :
    (fanoSpace M).length = 7 ^ M := by
  induction M with
  | zero => simp [fanoSpace]
  | succ M ih =>
    simp only [fanoSpace, List.length_flatMap, List.length_map, ih]
    have h_sum : (fanoGadget.map (fun _ => 7 ^ M)).sum = 7 * 7 ^ M := by
      simp [fanoGadget]
      omega
    rw [h_sum, Nat.pow_succ, Nat.mul_comm]

/-- Local character sum over F: equals 7 if δ = 0, and -1 if δ ∈ F. -/
def localCharSum (δ : Vec3) : Int :=
  (fanoGadget.map (fun x => charSign (inner3 δ x))).sum

theorem localCharSum_eq (δ : Vec3) :
    localCharSum δ = if δ == zero3 then 7 else -1 := by
  cases δ with
  | mk d1 d23 =>
    cases d23 with
    | mk d2 d3 =>
      cases d1 <;> cases d2 <;> cases d3 <;> decide

/-- Global unnormalized character sum ∑_{x ∈ F^M} (-1)^⟨δ, x⟩. -/
def globalCharSum (M : Nat) (δ : List Vec3) : Int :=
  ((fanoSpace M).map (fun x => charSign (innerGlobal δ x))).sum

/-- Multiplicativity of charSign under XOR. -/
theorem charSign_xor (a b : Bool) :
    charSign (xor a b) = charSign a * charSign b := by
  cases a <;> cases b <;> decide

/-- Helper: pulling a constant factor out of `List.sum` over Int. -/
theorem list_sum_mul_left (c : Int) (l : List Int) :
    (l.map (fun y => c * y)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

/-- Helper: pulling a right constant factor out of `List.sum` over Int. -/
theorem list_sum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

/-- Helper: sum over `flatMap` over Int. -/
theorem list_sum_flatMap {α : Type} (l : List α) (f : α → List Int) :
    ((l.flatMap f).sum) = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append, ih]

/--
**Product Factorization of Global Character Sum:**
For any head mask d and tail mask ds of length M,
∑_{x ∈ F^{M+1}} (-1)^⟨d::ds, x⟩ = localCharSum(d) * globalCharSum(M, ds).
-/
theorem globalCharSum_succ (M : Nat) (d : Vec3) (ds : List Vec3) :
    globalCharSum (M + 1) (d :: ds) = localCharSum d * globalCharSum M ds := by
  have h_unfold : globalCharSum (M + 1) (d :: ds) =
      ((fanoGadget.flatMap (fun x0 => (fanoSpace M).map (fun xs => x0 :: xs))).map
        (fun x => charSign (innerGlobal (d :: ds) x))).sum := rfl
  rw [h_unfold, List.map_flatMap, list_sum_flatMap]
  have h_inner : ∀ x0 : Vec3,
      (((fanoSpace M).map (fun xs => x0 :: xs)).map
        (fun x => charSign (innerGlobal (d :: ds) x))).sum =
      charSign (inner3 d x0) * globalCharSum M ds := by
    intro x0
    unfold globalCharSum
    rw [← list_sum_mul_left]
    congr 1
    induction (fanoSpace M) with
    | nil => simp
    | cons xs xss ih =>
      simp only [List.map_cons, innerGlobal, charSign_xor, ih]
  have h_map : (fanoGadget.map (fun x0 =>
      (((fanoSpace M).map (fun xs => x0 :: xs)).map
        (fun x => charSign (innerGlobal (d :: ds) x))).sum)) =
      (fanoGadget.map (fun x0 => charSign (inner3 d x0) * globalCharSum M ds)) := by
    congr 1
    funext x0
    exact h_inner x0
  rw [h_map, list_sum_mul_right]
  rfl

/--
**Lemma 2.1 Global Form (Fano Product Character Sum):**
For any M and any global mask δ ∈ (F_2^3)^M of length M,
∑_{x ∈ F^M} (-1)^⟨δ, x⟩ = 7^{M - wt_g(δ)} * (-1)^{wt_g(δ)}.
Dividing by |F^M| = 7^M yields E_{x ~ I}[(-1)^⟨δ, x⟩] = (-1/7)^{wt_g(δ)}.
-/
theorem fano_product_character_sum (M : Nat) (δ : List Vec3) (hM : δ.length = M) :
    globalCharSum M δ = (7 : Int) ^ (M - gadgetWeight δ) * (-1 : Int) ^ (gadgetWeight δ) := by
  induction δ generalizing M with
  | nil =>
    simp at hM
    subst hM
    simp [globalCharSum, fanoSpace, gadgetWeight, charSign, innerGlobal]
  | cons d ds ih =>
    simp only [List.length_cons] at hM
    subst hM
    rw [globalCharSum_succ, localCharSum_eq, ih ds.length rfl]
    simp only [gadgetWeight, isNonZero3]
    by_cases hd : (d == zero3) = true
    · simp only [hd, ↓reduceIte, Nat.zero_add]
      have h_le : gadgetWeight ds ≤ ds.length := by
        clear hd d ih
        induction ds with
        | nil => simp [gadgetWeight]
        | cons u us ihu =>
          simp only [gadgetWeight, List.length_cons, isNonZero3]
          split <;> omega
      have h_sub : ds.length + 1 - gadgetWeight ds = (ds.length - gadgetWeight ds) + 1 := by omega
      rw [h_sub, Int.pow_succ, Int.mul_left_comm, Int.mul_assoc]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h_sub : ds.length + 1 - (1 + gadgetWeight ds) = ds.length - gadgetWeight ds := by omega
      rw [h_sub, Nat.add_comm 1 (gadgetWeight ds), Int.pow_succ]
      rw [Int.mul_comm (-1 : Int), Int.mul_assoc]

end FanoProductCharacter