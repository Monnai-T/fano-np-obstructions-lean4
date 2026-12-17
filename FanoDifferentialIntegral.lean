import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace FanoObstruction

abbrev F2 := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F2

def dderiv {n : ℕ} (v : Vec n) (f : Vec n → F2) (x : Vec n) : F2 :=
  f (x + v) + f x

def basisVec {n : ℕ} (i : Fin n) : Vec n :=
  fun j => if j = i then 1 else 0

def monomial {n : ℕ} (S : Finset (Fin n)) (x : Vec n) : F2 :=
  ∏ i ∈ S, x i

def evalANF {n : ℕ} (c : Finset (Fin n) → F2) (x : Vec n) : F2 :=
  ∑ S : Finset (Fin n), c S * monomial S x

def indVec {n : ℕ} (T : Finset (Fin n)) : Vec n :=
  fun j => if j ∈ T then 1 else 0

/-! ### 1. Discrete Derivatives over $\mathbb{F}_2$ -/

lemma f2_cases (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma dderiv_const {n : ℕ} (v : Vec n) (c : F2) (x : Vec n) :
    dderiv v (fun _ => c) x = 0 := by
  simp only [dderiv]
  exact CharTwo.add_self_eq_zero c

lemma dderiv_linear {n : ℕ} (v ℓ : Vec n) (c : F2) (x : Vec n) :
    dderiv v (fun y => (∑ i, ℓ i * y i) + c) x = ∑ i, ℓ i * v i := by
  simp only [dderiv, Pi.add_apply]
  have h1 : (∑ i, ℓ i * (x i + v i)) = (∑ i, ℓ i * x i) + (∑ i, ℓ i * v i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1]
  calc
    (∑ i, ℓ i * x i) + (∑ i, ℓ i * v i) + c + ((∑ i, ℓ i * x i) + c)
      = ((∑ i, ℓ i * x i) + (∑ i, ℓ i * x i)) + (c + c) + (∑ i, ℓ i * v i) := by ring
    _ = 0 + 0 + (∑ i, ℓ i * v i) := by
      rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
    _ = ∑ i, ℓ i * v i := by ring

theorem third_dderiv_eq_zero_of_affine_dderiv {n : ℕ} (f : Vec n → F2)
    (h_aff : ∀ v : Vec n, ∃ (ℓ : Vec n) (c : F2), ∀ x : Vec n, dderiv v f x = (∑ i, ℓ i * x i) + c) :
    ∀ u v w x : Vec n, dderiv u (dderiv v (dderiv w f)) x = 0 := by
  intro u v w x
  rcases h_aff w with ⟨ℓ, c, hw⟩
  have hw_fun : dderiv w f = fun y => (∑ i, ℓ i * y i) + c := funext hw
  have hv_fun : dderiv v (dderiv w f) = fun _ => ∑ i, ℓ i * v i := by
    rw [hw_fun]
    ext y
    exact dderiv_linear v ℓ c y
  rw [hv_fun]
  exact dderiv_const u (∑ i, ℓ i * v i) x

/-! ### 2. Action on Monomials and ANF along Basis Vectors -/

lemma monomial_add_basis_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (x : Vec n) :
    monomial S (x + basisVec i) = monomial S x + monomial (S.erase i) x := by
  simp only [monomial]
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  have h_eval_i : (x + basisVec i) i = x i + 1 := by simp [basisVec]
  have h_prod_erase : (∏ j ∈ S.erase i, (x + basisVec i) j) = ∏ j ∈ S.erase i, x j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [basisVec, hji]
  rw [h_eval_i, h_prod_erase]
  ring

lemma monomial_add_basis_not_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (x : Vec n) :
    monomial S (x + basisVec i) = monomial S x := by
  simp only [monomial]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [basisVec, hji]

lemma dderiv_basis_monomial {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Vec n) :
    dderiv (basisVec i) (monomial S) x = if i ∈ S then monomial (S.erase i) x else 0 := by
  simp only [dderiv]
  split_ifs with hi
  · rw [monomial_add_basis_mem S i hi x]
    calc
      monomial S x + monomial (S.erase i) x + monomial S x
        = (monomial S x + monomial S x) + monomial (S.erase i) x := by ring
      _ = 0 + monomial (S.erase i) x := by rw [CharTwo.add_self_eq_zero]
      _ = monomial (S.erase i) x := zero_add _
  · rw [monomial_add_basis_not_mem S i hi x]
    exact CharTwo.add_self_eq_zero _

/-- Single basis derivative of an ANF shifts coefficients from `insert i U` to `U` (for `i ∉ U`). -/
lemma dderiv_basis_evalANF {n : ℕ} (i : Fin n) (c : Finset (Fin n) → F2) (x : Vec n) :
    dderiv (basisVec i) (evalANF c) x =
    evalANF (fun U => if i ∉ U then c (insert i U) else 0) x := by
  simp only [dderiv, evalANF, ← Finset.sum_add_distrib]
  have h_step :
      (∑ S : Finset (Fin n), (c S * monomial S (x + basisVec i) + c S * monomial S x)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), c S * monomial (S.erase i) x := by
    have h_term : ∀ S : Finset (Fin n),
        c S * monomial S (x + basisVec i) + c S * monomial S x =
        if i ∈ S then c S * monomial (S.erase i) x else 0 := by
      intro S
      rw [← mul_add]
      have hd : monomial S (x + basisVec i) + monomial S x = dderiv (basisVec i) (monomial S) x := rfl
      rw [hd, dderiv_basis_monomial]
      split_ifs <;> ring
    simp_rw [h_term]
    symm
    exact Finset.sum_filter _ _
  have h_rhs :
      (∑ U : Finset (Fin n), (if i ∉ U then c (insert i U) else 0) * monomial U x) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => i ∉ U), c (insert i U) * monomial U x := by
    have h_term : ∀ U : Finset (Fin n),
        (if i ∉ U then c (insert i U) else 0) * monomial U x =
        if i ∉ U then c (insert i U) * monomial U x else 0 := by
      intro U
      split_ifs <;> ring
    simp_rw [h_term]
    symm
    exact Finset.sum_filter _ _
  rw [h_step, h_rhs]
  refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, heq]
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact ⟨insert i U, by simp, Finset.erase_insert hU⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.insert_erase hS]

/-! ### 3. Möbius Inversion and Uniqueness of ANF -/

lemma monomial_indVec_eq_one_iff {n : ℕ} (S T : Finset (Fin n)) :
    monomial S (indVec T) = 1 ↔ S ⊆ T := by
  simp only [monomial, indVec]
  constructor
  · intro h i hi
    by_contra hnot
    have hzero : (∏ j ∈ S, (if j ∈ T then (1 : F2) else 0)) = 0 :=
      Finset.prod_eq_zero hi (by simp [hnot])
    rw [hzero] at h
    exact zero_ne_one h
  · intro hsub
    refine Finset.prod_eq_one fun i hi => ?_
    simp [hsub hi]

lemma monomial_indVec_eq_zero_iff {n : ℕ} (S T : Finset (Fin n)) :
    monomial S (indVec T) = 0 ↔ ¬ (S ⊆ T) := by
  rw [← monomial_indVec_eq_one_iff]
  rcases f2_cases (monomial S (indVec T)) with h0 | h1
  · rw [h0]
    exact ⟨fun _ => zero_ne_one, fun _ => rfl⟩
  · rw [h1]
    exact ⟨fun h => absurd h one_ne_zero, fun h => absurd rfl h⟩

def anfCoeff {n : ℕ} (f : Vec n → F2) (S : Finset (Fin n)) : F2 :=
  ∑ T ∈ S.powerset, f (indVec T)

lemma evalANF_anfCoeff {n : ℕ} (f : Vec n → F2) (x : Vec n) :
    evalANF (anfCoeff f) x = f x := by
  have hx : x = indVec (Finset.univ.filter fun i => x i = 1) := by
    ext i
    simp only [indVec, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases f2_cases (x i) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hx]
  set A := Finset.univ.filter fun i => x i = 1
  simp only [evalANF, anfCoeff]
  have h_sum :
      (∑ S : Finset (Fin n), (∑ T ∈ S.powerset, f (indVec T)) * monomial S (indVec A))
      = ∑ S ∈ A.powerset, ∑ T ∈ S.powerset, f (indVec T) := by
    rw [← Finset.sum_subset (Finset.subset_univ A.powerset)]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hsub : S ⊆ A := Finset.mem_powerset.mp hS
      rw [(monomial_indVec_eq_one_iff S A).mpr hsub, mul_one]
    · intro S _ hnotS
      have hnsub : ¬ (S ⊆ A) := fun h => hnotS (Finset.mem_powerset.mpr h)
      rw [(monomial_indVec_eq_zero_iff S A).mpr hnsub, mul_zero]
  rw [h_sum]
  have h_swap :
      (∑ S ∈ A.powerset, ∑ T ∈ S.powerset, f (indVec T))
      = ∑ T ∈ A.powerset, (∑ S ∈ A.powerset.filter (fun S => T ⊆ S), (1 : F2)) * f (indVec T) := by
    simp_rw [Finset.sum_mul, one_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨S, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.Subset.trans hp.2 hp.1, hp.1, hp.2⟩
    · intro ⟨S₁, T₁⟩ _ ⟨S₂, T₂⟩ _ heq
      cases heq
      rfl
    · intro ⟨T, S⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      exact ⟨⟨S, T⟩, ⟨hp.2.1, hp.2.2⟩, rfl⟩
    · intro _ _
      rfl
  rw [h_swap]
  have h_filter_card : ∀ T ∈ A.powerset,
      (A.powerset.filter (fun S => T ⊆ S)).card = 2 ^ (A \ T).card := by
    intro T hT
    have hTA : T ⊆ A := Finset.mem_powerset.mp hT
    have h_bij : A.powerset.filter (fun S => T ⊆ S) = (A \ T).powerset.image (fun U => T ∪ U) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hSA, hTS⟩
        refine ⟨S \ T, Finset.sdiff_subset_sdiff hSA (Finset.Subset.refl T), ?_⟩
        exact Finset.union_sdiff_of_subset hTS
      · rintro ⟨U, hU, rfl⟩
        refine ⟨Finset.union_subset hTA (Finset.Subset.trans hU Finset.sdiff_subset), Finset.subset_union_left⟩
    rw [h_bij, Finset.card_image_of_injOn, Finset.card_powerset]
    intro U₁ hU₁ U₂ hU₂ heq
    dsimp only at heq
    have hd1 : Disjoint T U₁ := Finset.disjoint_left.mpr fun z hzT hzU =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₁ hzU)).2 hzT
    have hd2 : Disjoint T U₂ := Finset.disjoint_left.mpr fun z hzT hzU =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₂ hzU)).2 hzT
    calc
      U₁ = (T ∪ U₁) \ T := (Finset.union_sdiff_cancel_left hd1).symm
      _ = (T ∪ U₂) \ T := by rw [heq]
      _ = U₂ := Finset.union_sdiff_cancel_left hd2
  rw [Finset.sum_eq_single A]
  · have hAA : (A.powerset.filter (fun S => A ⊆ S)).card = 1 := by
      rw [h_filter_card A (Finset.mem_powerset.mpr (Finset.Subset.refl A)), Finset.sdiff_self, Finset.card_empty, pow_zero]
    simp [Finset.sum_const, hAA]
  · intro T hT hTneA
    have hTA : T ⊆ A := Finset.mem_powerset.mp hT
    have h_nonempty : (A \ T).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hTneA (Finset.Subset.antisymm hTA h))
    have h_pos : 0 < (A \ T).card := Finset.card_pos.mpr h_nonempty
    have h_even : (2 : F2) ^ (A \ T).card = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h_pos)
      rw [hm, pow_succ]
      have h2 : (2 : F2) = 0 := rfl
      simp [h2]
    rw [Finset.sum_const, nsmul_eq_mul, h_filter_card T hT, Nat.cast_pow, Nat.cast_ofNat, h_even, zero_mul, zero_mul]
  · intro hAnot
    exfalso
    exact hAnot (Finset.mem_powerset.mpr (Finset.Subset.refl A))

lemma anfCoeff_unique {n : ℕ} (c : Finset (Fin n) → F2) (hzero : ∀ x, evalANF c x = 0) :
    ∀ S, c S = 0 := by
  intro S
  induction h_card : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    have h_eval := hzero (indVec S)
    simp only [evalANF] at h_eval
    rw [Finset.sum_eq_single S] at h_eval
    · rwa [(monomial_indVec_eq_one_iff S S).mpr (Finset.Subset.refl S), mul_one] at h_eval
    · intro T _ hTneS
      by_cases hTS : T ⊆ S
      · have h_lt : T.card < k := by
          rw [← h_card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTneS⟩)
        rw [ih T.card h_lt T rfl, zero_mul]
      · rw [(monomial_indVec_eq_zero_iff T S).mpr hTS, mul_zero]
    · intro hSnot
      exfalso
      exact hSnot (Finset.mem_univ S)

/-! ### 4. Main Theorem: Quadratic Integral ($\deg \le 2$) -/

theorem quadratic_integral_of_affine_dderiv {n : ℕ} (f : Vec n → F2)
    (h_aff : ∀ v : Vec n, ∃ (ℓ : Vec n) (c : F2), ∀ x : Vec n, dderiv v f x = (∑ i, ℓ i * x i) + c) :
    ∀ S : Finset (Fin n), 3 ≤ S.card → anfCoeff f S = 0 := by
  intro S hS3
  obtain ⟨i₁, hi₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS₁_card : 2 ≤ (S.erase i₁).card := by
    rw [Finset.card_erase_of_mem hi₁S]
    omega
  obtain ⟨i₂, hi₂S₁⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i₁).card)
  have hi₂S : i₂ ∈ S := (Finset.mem_erase.mp hi₂S₁).2
  have hS₂_card : 1 ≤ ((S.erase i₁).erase i₂).card := by
    rw [Finset.card_erase_of_mem hi₂S₁]
    omega
  obtain ⟨i₃, hi₃S₂⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i₁).erase i₂).card)
  have hi₃S₁ : i₃ ∈ S.erase i₁ := (Finset.mem_erase.mp hi₃S₂).2
  have hi₃S : i₃ ∈ S := (Finset.mem_erase.mp hi₃S₁).2
  have h_third_zero : ∀ x : Vec n, dderiv (basisVec i₁) (dderiv (basisVec i₂) (dderiv (basisVec i₃) f)) x = 0 :=
    third_dderiv_eq_zero_of_affine_dderiv f h_aff (basisVec i₁) (basisVec i₂) (basisVec i₃)
  have h_step3 : dderiv (basisVec i₃) f =
      evalANF (fun U => if i₃ ∉ U then anfCoeff f (insert i₃ U) else 0) := by
    ext y
    conv_lhs => arg 2; ext z; rw [← evalANF_anfCoeff f z]
    exact dderiv_basis_evalANF i₃ (anfCoeff f) y
  have h_step2 : dderiv (basisVec i₂) (dderiv (basisVec i₃) f) =
      evalANF (fun U => if i₂ ∉ U then (if i₃ ∉ insert i₂ U then anfCoeff f (insert i₃ (insert i₂ U)) else 0) else 0) := by
    rw [h_step3]
    ext y
    exact dderiv_basis_evalANF i₂ _ y
  have h_step1 : dderiv (basisVec i₁) (dderiv (basisVec i₂) (dderiv (basisVec i₃) f)) =
      evalANF (fun U => if i₁ ∉ U then
        (if i₂ ∉ insert i₁ U then (if i₃ ∉ insert i₂ (insert i₁ U) then anfCoeff f (insert i₃ (insert i₂ (insert i₁ U))) else 0) else 0) else 0) := by
    rw [h_step2]
    ext y
    exact dderiv_basis_evalANF i₁ _ y
  let U₀ := ((S.erase i₃).erase i₂).erase i₁
  have h_coeff_U₀ := anfCoeff_unique _ (fun x => by rw [← h_step1]; exact h_third_zero x) U₀
  have h12 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂S₁).1
  have h23 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃S₂).1
  have h13 : i₃ ≠ i₁ := (Finset.mem_erase.mp hi₃S₁).1
  have hU₀_not1 : i₁ ∉ U₀ := Finset.notMem_erase i₁ _
  have hU₀_not2 : i₂ ∉ insert i₁ U₀ := by
    simp only [U₀, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨h12, fun h => h.2.1 rfl⟩
  have hU₀_not3 : i₃ ∉ insert i₂ (insert i₁ U₀) := by
    simp only [U₀, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨h23, h13, fun h => h.2.2.1 rfl⟩
  have hU₀_ins : insert i₃ (insert i₂ (insert i₁ U₀)) = S := by
    ext z
    simp only [U₀, Finset.mem_insert, Finset.mem_erase]
    by_cases hz1 : z = i₁ <;> by_cases hz2 : z = i₂ <;> by_cases hz3 : z = i₃ <;> simp_all
  simp only [hU₀_not1, hU₀_not2, hU₀_not3, not_false_eq_true, ↓reduceIte, hU₀_ins] at h_coeff_U₀
  exact h_coeff_U₀

end FanoObstruction