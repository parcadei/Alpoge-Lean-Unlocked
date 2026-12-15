import Mathlib
import P.SmallRangeSequence_M45041
import P.PolynomialRingProperty_M49594

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2

open Finset residue_matrix_condition_6.WeierstrassPolynomials_1.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def iterated_derivation_1 (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem iterate_derivation_eq_linear_map_pow (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem iterated_derivation_add_3 (D : Derivation ℂ B B) (k : ℕ) (a b : B) : iterated_derivation_1 D k (a + b) = iterated_derivation_1 D k a + iterated_derivation_1 D k b := by
  simp [iterated_derivation_1, map_add, smul_add]

theorem iterated_derivation_sum {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    iterated_derivation_1 D k (∑ i ∈ s, f i) = ∑ i ∈ s, iterated_derivation_1 D k (f i) := by
  simp [iterated_derivation_1, map_sum, smul_sum]

theorem iterated_derivation_smul (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : iterated_derivation_1 D k (c • b) = c • iterated_derivation_1 D k b := by
  simp [iterated_derivation_1, map_smul, smul_comm c]

theorem complex_inv_factorial_mul_choose (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := residue_matrix_condition_6.G.WeierstrassReduction.choose_mul_factorials (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem iterated_derivation_mul (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    iterated_derivation_1 D k (a * b) = ∑ weighted_polynomial_degree ∈ antidiagonal k, iterated_derivation_1 D weighted_polynomial_degree.1 a * iterated_derivation_1 D weighted_polynomial_degree.2 b := by
  unfold iterated_derivation_1
  rw [← iterate_derivation_eq_linear_map_pow, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    residue_matrix_condition_6.G.WeierstrassReduction.iterate_derivation_mul_3, smul_sum]
  refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
  obtain ⟨i, j⟩ := weighted_polynomial_degree
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← iterate_derivation_eq_linear_map_pow, ← iterate_derivation_eq_linear_map_pow, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    complex_inv_factorial_mul_choose]
  rfl

def multiindex_iterated_derivation {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • iterated_partial_derivative_1 δ μ b

theorem empty_derivation_eq_self (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : iterated_partial_derivative_1 δ μ b = b := rfl

theorem iterated_partial_derivative_eq_iterate_tail {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    iterated_partial_derivative_1 δ μ b = (⇑(δ 0))^[μ 0] (iterated_partial_derivative_1 (fun j => δ j.succ) μ.tail b) := by
  unfold iterated_partial_derivative_1
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem iterated_derivation_head_tail {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    multiindex_iterated_derivation δ μ b = iterated_derivation_1 (δ 0) (μ 0) (multiindex_iterated_derivation (fun j => δ j.succ) μ.tail b) := by
  unfold multiindex_iterated_derivation iterated_derivation_1
  rw [iterated_partial_derivative_eq_iterate_tail, iterate_derivation_eq_linear_map_pow, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem iterated_derivation_add_1 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    multiindex_iterated_derivation δ μ (a + b) = multiindex_iterated_derivation δ μ a + multiindex_iterated_derivation δ μ b := by
  induction n with
  | zero => simp [multiindex_iterated_derivation, empty_derivation_eq_self, smul_add]
  | succ n ih => rw [iterated_derivation_head_tail, iterated_derivation_head_tail, iterated_derivation_head_tail, ih, iterated_derivation_add_3]

theorem iterated_derivation_smul_1 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    multiindex_iterated_derivation δ μ (c • b) = c • multiindex_iterated_derivation δ μ b := by
  induction n with
  | zero => simp [multiindex_iterated_derivation, empty_derivation_eq_self]
  | succ n ih => rw [iterated_derivation_head_tail, iterated_derivation_head_tail, ih, iterated_derivation_smul]

theorem iterated_derivation_sum_1 {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : multiindex_iterated_derivation δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, multiindex_iterated_derivation δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := iterated_derivation_add_1 δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, iterated_derivation_add_1, ih]

theorem iterated_derivation_zero_3 (D : Derivation ℂ B B) (k : ℕ) : iterated_derivation_1 D k (0 : B) = 0 := by
  simp [iterated_derivation_1]

theorem iterated_derivation_one_1 (D : Derivation ℂ B B) (k : ℕ) : iterated_derivation_1 D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [iterated_derivation_1]
  · simp only [iterated_derivation_1, ← iterate_derivation_eq_linear_map_pow, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [iterate_derivation_eq_linear_map_pow, map_zero, smul_zero]
    simp

theorem multi_derivation_one {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    multiindex_iterated_derivation δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [multiindex_iterated_derivation, empty_derivation_eq_self, this]
  | succ n ih =>
    rw [iterated_derivation_head_tail, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, iterated_derivation_one_1]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, iterated_derivation_zero_3, if_neg this]

theorem finsupp_cons_add_cons {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem finsupp_tail_add {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem multi_derivation_mul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    multiindex_iterated_derivation δ μ (a * b) = ∑ p ∈ antidiagonal μ, multiindex_iterated_derivation δ p.1 a * multiindex_iterated_derivation δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [multiindex_iterated_derivation, empty_derivation_eq_self]
  | succ n ih =>
    rw [iterated_derivation_head_tail, ih, iterated_derivation_sum]
    simp only [iterated_derivation_mul]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← finsupp_tail_add, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, finsupp_cons_add_cons, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [iterated_derivation_head_tail, iterated_derivation_head_tail]

theorem map_inv_nat_cast_smul (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem derivation_taylor_series_apply {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    derivation_taylor_series_2 δ α b μ = α (multiindex_iterated_derivation δ μ b) := by
  unfold derivation_taylor_series_2 multiindex_iterated_derivation
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := map_inv_nat_cast_smul α _ hP (iterated_partial_derivative_1 δ μ b)
  push_cast at this
  rw [this]

theorem coeff_derivation_taylor_series_1 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (derivation_taylor_series_2 δ α b) = α (multiindex_iterated_derivation δ μ b) :=
  derivation_taylor_series_apply δ α b μ

def derivation_taylor_hom_1 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := derivation_taylor_series_2 δ α
  map_one' := by
    ext μ
    rw [coeff_derivation_taylor_series_1, multi_derivation_one, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [coeff_derivation_taylor_series_1, multi_derivation_mul, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, coeff_derivation_taylor_series_1, coeff_derivation_taylor_series_1]
  map_zero' := by
    ext μ
    have h := iterated_derivation_add_1 δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [coeff_derivation_taylor_series_1, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, coeff_derivation_taylor_series_1, coeff_derivation_taylor_series_1, coeff_derivation_taylor_series_1, iterated_derivation_add_1, map_add]

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.Z

theorem polynomial_identity_theorem : polynomial_identity_property_1 := by
  intro B _ _ n δ _ α
  exact ⟨MatrixSubspaces_2.derivation_taylor_hom_1 δ α, fun _ => rfl⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1.Z
