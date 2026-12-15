module

public import P.StableUnderBaseChangedEndomorphism_M41642
public import P.LogQuadraticBound_M64423
public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
open weighted_atlas_transform
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def exists_map_of_aeval_eq_zero_iff (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (cont_diff_and_polynomial_of_linear_generators (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem initial_term_apply (e : ℕ) (x : Fin e → W) : exists_map_of_aeval_eq_zero_iff K e x = ∑ i : Fin e, cont_diff_and_polynomial_of_linear_generators (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [exists_map_of_aeval_eq_zero_iff, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem arithmetic_action_eq_tensor_sum {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    exists_map_of_aeval_eq_zero_iff K e (arithmeticAction_1 W t x) = ∑ j, cont_diff_and_polynomial_of_linear_generators (f j) ⊗ₜ x j := by
  simp only [initial_term_apply, binary_map_apply_eq_sum, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem initial_term_smul {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    exists_map_of_aeval_eq_zero_iff K e' (arithmeticAction_1 W (rectangular_polynomial_matrix q e e') x) = cont_diff_and_polynomial_of_linear_generators q • exists_map_of_aeval_eq_zero_iff K e x := by
  rw [arithmetic_action_eq_tensor_sum (fun i : Fin e => q * X ^ (i : ℕ)) (rectangular_polynomial_matrix q e e') (fun _ _ => rfl) x
    fun j => .inl (NumberFieldGenerationBounds.degree_mul_lt le_rfl (NumberFieldGenerationBounds.degree_x_pow_lt j.2) h), initial_term_apply, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem shifted_tensor_expansion (c : K) (e : ℕ) (u : Fin e → W) :
    exists_map_of_aeval_eq_zero_iff K e (arithmeticAction_1 W (symmetric_power_matrix (projective_point_matrix (c : OnePoint K)) e) u) = ∑ j : Fin e, cont_diff_and_polynomial_of_linear_generators ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine arithmetic_action_eq_tensor_sum _ _ (fun r j => ?_) u fun j => .inl (NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 (by simp [natDegree_pow]))
  simp [symmetric_power_matrix, matrix_row_polynomial, projective_point_matrix, sub_eq_add_neg]

theorem binary_monomial_action_initial_term (c : K) (e : ℕ) (x : Fin e → W) : specializes_to c (exists_map_of_aeval_eq_zero_iff K e x) (arithmeticAction_1 W (binary_monomial_row (c, 1) e) x ()) := by
  rw [initial_term_apply, binary_map_apply_eq_sum]
  exact specializes_sum _ fun i _ => by simpa [binary_monomial_row] using specializes_to_pure_tensor c (X ^ (i : ℕ)) (x i)

theorem denominator_degree_constraint {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (cont_diff_and_polynomial_of_linear_generators q)⁻¹) • exists_map_of_aeval_eq_zero_iff K e' y ∈ place_subalgebra_1 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, exists_map_of_aeval_eq_zero_iff K e x = exists_map_of_aeval_eq_zero_iff K e' y := by
  refine ⟨arithmeticAction_1 W (rectangular_polynomial_matrix (1 : K[X]) e' e) y, ?_⟩
  rw [arithmetic_action_eq_tensor_sum (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (rectangular_polynomial_matrix 1 e' e) (fun _ _ => by simp [rectangular_polynomial_matrix]) y, initial_term_apply]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp NumberFieldGenerationBounds.degree_x_pow_lt fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := rat_linear_map_mem_lie_subalgebra φ h
  rw [map_smul, initial_term_apply, fourier_coeff_sum_smul, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (mem_infty_iff_degree_le c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : Fin_101.{0} K} {a : Inv_100 M}

def siegel_tensor_condition (a : Inv_100 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = exists_map_of_aeval_eq_zero_iff K e y

theorem siegel_tensor_condition.siegel_tensor_linear_combination (h : a.divisor_degree_bound) {w w'} (hw : siegel_tensor_condition a w) (hw' : siegel_tensor_condition a w') (q q' : K[X]) :
    siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w + cont_diff_and_polynomial_of_linear_generators q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have lie_bracket_eq_zero_of_ne : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (NumberFieldGenerationBounds.map_coefficient_matrix_le h he ⟨y, hy, rfl⟩) (NumberFieldGenerationBounds.map_coefficient_matrix_le h lie_bracket_eq_zero_of_ne ⟨y', hy', rfl⟩),
    by rw [map_add, initial_term_smul he, initial_term_smul lie_bracket_eq_zero_of_ne]⟩

theorem siegel_tensor_condition.siegel_condition_of_smul (h : a.IsSaturated_1) {c : K} {w} (hw : w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : siegel_tensor_condition a (exists_universal_support_polynomial c • w)) : siegel_tensor_condition a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, exists_universal_support_polynomial c • u = exists_universal_support_polynomial c • u' → u = u' := fun h =>
    smul_right_injective _ (universal_support_ne_zero c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, initial_term_apply])⟩
  | succ e =>
    have h₀ : arithmeticAction_1 M.W (binary_monomial_row (c, 1) (e + 1)) y () = 0 := (he ▸ binary_monomial_action_initial_term c _ y).plane_interpolation_bound (specializes_to_zero hw)
    have hk : y ∈ (int_102.Sub.exi_108 (M := M.toint_102) (binary_monomial_row (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [binary_monomial_bound_of_ne_zero (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, affine_matrix_eq_coeff_matrix, initial_term_smul (Nat.add_le_add_left natDegree_linear_le e), ← transform_linear_factor]
    simp [sub_eq_add_neg]

theorem siegel_tensor_condition.saturated_cancel_polynomial_smul [IsAlgClosed K] (h : a.IsSaturated_1) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w)) :
    siegel_tensor_condition a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.siegel_tensor_linear_combination h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, transform_linear_factor, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.siegel_condition_of_smul h (place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.divisor_degree_bound) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.siegel_tensor_linear_combination h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.siegel_tensor_linear_combination h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denom_mul_eq_num r]
    congr 1; ring

theorem exists_embedding_of_subset [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = exists_map_of_aeval_eq_zero_iff K e y := by
  have hs : Inv_100.IsSaturated_1 (M := M) fun _ => ⊤ := fun _ _ _ _ => int_102.Sub.matrix_comap_top _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [initial_term_apply]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.saturated_cancel_polynomial_smul hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def bounded_aeval_of_common_denominator (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_unit_submodule_iff {A : M.Sub Unit} {x : M.W} : x ∈ bounded_aeval_of_common_denominator A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem complexity_bound_mono {A B : M.Sub Unit} (h : A ≤ B) : bounded_aeval_of_common_denominator A ≤ bounded_aeval_of_common_denominator B := Submodule.comap_mono h
theorem le_of_test_set_subset {A B : M.Sub Unit} (h : ∀ x ∈ bounded_aeval_of_common_denominator A, x ∈ bounded_aeval_of_common_denominator B) : A ≤ B := fun x hx => h (x ()) hx

theorem specializes_mem_fiber [IsAlgClosed K] (𝔟 : SaturatedSiegelFamilyData M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : specializes_to s w x) :
    x ∈ bounded_aeval_of_common_denominator (𝔟.exi_113 (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have wed_100 := specializes_to_polynomial_smul q' hx
  obtain ⟨e, y, hy, he⟩ := h.saturated_cancel_polynomial_smul 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact mem_place_subalgebra_of_specializes_to wed_100
  have hy' : arithmeticAction_1 M.W (binary_monomial_row (s, 1) e) y () ∈ bounded_aeval_of_common_denominator (𝔟.exi_113 (s, 1)) :=
    complexity_bound_mono (le_iSup (fun e => (𝔟.b e).map (binary_monomial_row (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at wed_100
  rw [← wed_100.plane_interpolation_bound (binary_monomial_action_initial_term s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
