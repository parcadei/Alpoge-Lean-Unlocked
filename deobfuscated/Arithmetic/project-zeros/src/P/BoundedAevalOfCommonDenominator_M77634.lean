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

private theorem polynomial_transform_smul (c : K) (p : K[X]) : c • cont_diff_and_polynomial_of_linear_generators p = cont_diff_and_polynomial_of_linear_generators (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem generated_degree_finset_sum {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • cont_diff_and_polynomial_of_linear_generators (X ^ (r : ℕ)) = cont_diff_and_polynomial_of_linear_generators f := by
  rw [sum_fin (fun i a => a • cont_diff_and_polynomial_of_linear_generators (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [polynomial_transform_smul, smul_X_eq_monomial, ← map_sum]
  exact congrArg cont_diff_and_polynomial_of_linear_generators (sum_monomial_eq f)
variable (K) in
def exists_map_of_aeval_eq_zero_iff (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (cont_diff_and_polynomial_of_linear_generators (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem initial_term_apply (e : ℕ) (x : Fin e → W) : exists_map_of_aeval_eq_zero_iff K e x = ∑ i : Fin e, cont_diff_and_polynomial_of_linear_generators (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [exists_map_of_aeval_eq_zero_iff]

theorem arithmetic_action_eq_tensor_sum {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    exists_map_of_aeval_eq_zero_iff K e (arithmeticAction_1 W t x) = ∑ j, cont_diff_and_polynomial_of_linear_generators (f j) ⊗ₜ x j := by
  simp only [initial_term_apply, binary_map_apply_eq_sum, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, generated_degree_finset_sum hd]
  · simp [h0]

theorem initial_term_smul {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    exists_map_of_aeval_eq_zero_iff K e' (arithmeticAction_1 W (rectangular_polynomial_matrix q e e') x) = cont_diff_and_polynomial_of_linear_generators q • exists_map_of_aeval_eq_zero_iff K e x := by
  rw [arithmetic_action_eq_tensor_sum (fun j : Fin e => q * X ^ (j : ℕ)) (rectangular_polynomial_matrix q e e') (fun _ _ => rfl) x
    fun j => Or.inl (NumberFieldGenerationBounds.degree_mul_lt le_rfl (NumberFieldGenerationBounds.degree_x_pow_lt j.2) h), initial_term_apply, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem shifted_tensor_expansion (c : K) (e : ℕ) (u : Fin e → W) :
    exists_map_of_aeval_eq_zero_iff K e (arithmeticAction_1 W (symmetric_power_matrix (projective_point_matrix (c : OnePoint K)) e) u) = ∑ j : Fin e, cont_diff_and_polynomial_of_linear_generators ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  arithmetic_action_eq_tensor_sum _ _ (fun r j => by simp [symmetric_power_matrix, projective_point_matrix, matrix_row_polynomial, sub_eq_add_neg]) u
    fun j => Or.inl (NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 (by simp))

theorem binary_monomial_action_initial_term (c : K) (e : ℕ) (x : Fin e → W) : specializes_to c (exists_map_of_aeval_eq_zero_iff K e x) (arithmeticAction_1 W (binary_monomial_row (c, 1) e) x ()) := by
  rw [initial_term_apply, binary_map_apply_eq_sum]
  exact specializes_sum _ fun i _ => by simpa [binary_monomial_row] using specializes_to_pure_tensor c (X ^ (i : ℕ)) (x i)

theorem denominator_degree_constraint {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (cont_diff_and_polynomial_of_linear_generators q)⁻¹) • exists_map_of_aeval_eq_zero_iff K e' y ∈ place_subalgebra_1 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, exists_map_of_aeval_eq_zero_iff K e x = exists_map_of_aeval_eq_zero_iff K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := rat_linear_map_mem_lie_subalgebra φ h
    rw [LinearMap.map_smul, initial_term_apply, fourier_coeff_sum_smul, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      mem_infty_iff_degree_le c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨arithmeticAction_1 W (weighted_atlas_transform.trunc K e e') y, ?_⟩
  rw [arithmetic_action_eq_tensor_sum (fun j : Fin e' => X ^ (j : ℕ)) (weighted_atlas_transform.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp NumberFieldGenerationBounds.degree_x_pow_lt (hy j), initial_term_apply]
end Module

variable {M : Fin_101.{0} K} {a : Inv_100 M}

def siegel_tensor_condition (a : Inv_100 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = exists_map_of_aeval_eq_zero_iff K e y

theorem siegel_tensor_condition.siegel_tensor_linear_combination (h : a.divisor_degree_bound) {w w'} (hw : siegel_tensor_condition a w) (hw' : siegel_tensor_condition a w') (q q' : K[X]) :
    siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w + cont_diff_and_polynomial_of_linear_generators q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (NumberFieldGenerationBounds.map_coefficient_matrix_le h h1 (Submodule.mem_map_of_mem hy))
    (NumberFieldGenerationBounds.map_coefficient_matrix_le h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, initial_term_smul h1, initial_term_smul h2]

theorem siegel_tensor_condition.siegel_condition_of_smul (h : a.IsSaturated_1) {c : K} {w} (hw : w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : siegel_tensor_condition a (exists_universal_support_polynomial c • w)) : siegel_tensor_condition a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : arithmeticAction_1 M.W (binary_monomial_row (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ specializes_to_zero hw).plane_interpolation_bound (binary_monomial_action_initial_term c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (universal_support_ne_zero c) ?_⟩
    simp [he, initial_term_apply]
  | succ e =>
    have hk : y ∈ (int_102.Sub.exi_108 (M := M.toint_102) (binary_monomial_row (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [binary_monomial_bound_of_ne_zero (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (universal_support_ne_zero c) ?_
      show exists_universal_support_polynomial c • w = exists_universal_support_polynomial c • exists_map_of_aeval_eq_zero_iff K e z
      rw [he, ← hz, affine_matrix_eq_coeff_matrix, initial_term_smul (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        transform_linear_factor]

theorem siegel_tensor_condition.saturated_cancel_polynomial_smul [IsAlgClosed K] (h : a.IsSaturated_1) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w)) :
    siegel_tensor_condition a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← polynomial_transform_smul, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (siegel_tensor_condition.siegel_condition_of_smul h (place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← transform_linear_factor, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem siegel_tensor_condition.tensor_condition_cancel_linear (h : a.IsSaturated_1) {c : K} {w} (hw : w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators ((X - C c) ^ k * q) • w)) : siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (siegel_tensor_condition.siegel_condition_of_smul h (place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas c _) hw) ?_)
    rwa [smul_smul, ← transform_linear_factor, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.divisor_degree_bound) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ siegel_tensor_condition a (cont_diff_and_polynomial_of_linear_generators q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [initial_term_apply]⟩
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
  have hc : ∀ u, u ∈ clear (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [SaturatedSiegelFamilyData.const_top_apply]; exact Submodule.mem_top, by simp [initial_term_apply]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu wed_100 => exact add_mem hu wed_100
  obtain ⟨q, hq, hI⟩ := hc w
  exact (siegel_tensor_condition.saturated_cancel_polynomial_smul (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def bounded_aeval_of_common_denominator (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_unit_submodule_iff {A : M.Sub Unit} {x : M.W} : x ∈ bounded_aeval_of_common_denominator A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem complexity_bound_mono {A B : M.Sub Unit} (h : A ≤ B) : bounded_aeval_of_common_denominator A ≤ bounded_aeval_of_common_denominator B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem le_of_test_set_subset {A B : M.Sub Unit} (h : ∀ x ∈ bounded_aeval_of_common_denominator A, x ∈ bounded_aeval_of_common_denominator B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => mem_unit_submodule_iff.1 (h (y ()) (mem_unit_submodule_iff.2 hy))

theorem specializes_mem_fiber [IsAlgClosed K] (𝔟 : SaturatedSiegelFamilyData M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : specializes_to s w x) :
    x ∈ bounded_aeval_of_common_denominator (𝔟.exi_113 (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := siegel_tensor_condition.tensor_condition_cancel_linear 𝔟.sat (mem_place_subalgebra_of_specializes_to hx) q₀ _ (hq₀ ▸ hI)
  have wed_100 := (he ▸ specializes_to_polynomial_smul q₀ hx).plane_interpolation_bound (binary_monomial_action_initial_term s e y)
  refine complexity_bound_mono (le_iSup (fun e => (𝔟.b e).map (binary_monomial_row (s, 1) e)) e)
    (mem_unit_submodule_iff.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← wed_100, smul_smul, inv_mul_cancel₀ hs, one_smul]

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
