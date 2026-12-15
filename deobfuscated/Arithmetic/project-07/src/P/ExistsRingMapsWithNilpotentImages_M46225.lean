module

public import P.RationalAdjointSpan_M30052
public import P.SubspaceBoundOfTrivialKernel_M29584
public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform
namespace ProjectiveResidueMatrices
open int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem arithmetic_action_mem_constant_family (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => S).1) :
    arithmeticAction_1 M.W t x ∈ (deriv_eq_sum_of_weighted_sum fun _ : κ => S).1 := by
  refine (mem_coordinate_product_iff _ _).2 fun k => ?_
  have e : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [binary_map_apply_eq_sum]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((mem_coordinate_product_iff _ _).1 hx i)

theorem mem_constant_family_domain [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : arithmeticAction_1 M.W t x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => S).1) : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => S).1 := by
  have := arithmetic_action_mem_constant_family t⁻¹ hx
  rwa [matrix_action_comp_1, Matrix.nonsing_inv_mul t ht.isUnit, one_matrix_action] at this

theorem map_size_le (t : Matrix κ ι K) (A : M.Sub ι) : eta_100 (M := M) (A.map t) ≤ eta_100 A := by
  rw [weight_eq_map_add_inf_ker t A]
  exact le_add_of_nonneg_right (subspace_measure_nonneg_1 _)

theorem measure_le_transformed_measure (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    eta_100 A ≤ eta_100 (M := M) (A ⊓ Z.exi_108 t) + eta_100 B := by
  have h₁ := weight_eq_map_add_inf_ker t A
  have h₂ := weight_eq_map_add_inf_ker t (A ⊓ Z.exi_108 t)
  have h₃ := weight_sup_add_weight_inf (M := M) (A.map t) Z
  have h₄ := weight_sup_add_weight_inf B Z
  have h₅ := ratio_multiplier_mono (M := M) (sup_le h le_sup_right)
  have h₆ := subspace_measure_nonneg_1 (B ⊓ Z)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (monotone_setoid_comap t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem generation_bound_mono {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g A e ≤ NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g' A e := by
  have hl : matrix_row_polynomial g 0 = C c * matrix_row_polynomial g' 0 := by simp [matrix_row_polynomial, h, mul_add, mul_assoc]
  have := NumberFieldGenerationBounds.polynomial_matrix_degree_bound_3 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * matrix_row_polynomial g 1 ^ (e - 1 - i), NumberFieldGenerationBounds.degree_mul_lt (m := 0) (by rw [← C_pow, natDegree_C]) (NumberFieldGenerationBounds.row_polynomial_pow_degree_lt g hi) le_rfl, by
      simp only [NumberFieldGenerationBounds.is_transcendence_basis_sum_elim, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [NumberFieldGenerationBounds.truncated_matrix_id, int_102.Sub.map_one_1] at this

theorem invariant_family_rank_sum {a : Inv_100 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    eta_100 (a e) ≤ ∑ r ∈ Finset.range e, eta_100 (M := M) ((a (r + 1)).map (binary_monomial_row p (r + 1))) := by
  induction e with
  | zero => rw [sub_eq_of_is_empty (a 0) ⊥, bottom_weight_eq_zero, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, weight_eq_map_add_inf_ker (binary_monomial_row p (e + 1)), binary_monomial_bound_of_ne_zero hp, inf_comm, ← map_inf_preimage_eq]
    linarith [map_size_le (linear_form_mul_matrix p.2 (-p.1) e) ((a (e + 1)).exi_108 (linear_form_mul_matrix p.2 (-p.1) e)), ratio_multiplier_mono (h e)]

theorem monomial_row_mul_coefficient_matrix (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    binary_monomial_row (s, 1) e' * rectangular_polynomial_matrix q e e' = q.eval s • binary_monomial_row (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, binary_monomial_row, rectangular_polynomial_matrix, this, mul_comm]

variable {k : ℕ} (D : Data_1 M k)

def indexed_matrix_polynomial (i : ℕ) : K[X] := ∏ v, matrix_row_polynomial (D.g v) 0 ^ i

theorem nat_degree_row_product_le (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, matrix_row_polynomial (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => NumberFieldGenerationBounds.nat_degree_row_pow_le _ 0 i).trans_eq (smul_eq_mul ..))

theorem nat_degree_le_mul (i : ℕ) : (indexed_matrix_polynomial D i).natDegree ≤ k * i := by
  simpa [indexed_matrix_polynomial] using nat_degree_row_product_le D Finset.univ i

def exists_ring_maps_with_nilpotent_images (S : M.Sub Unit) (i : ℕ) : Inv_100 M := fun e =>
  (D.map_111 (k * i + e) ⊓ deriv_eq_sum_of_weighted_sum fun _ => S).exi_108 (rectangular_polynomial_matrix (indexed_matrix_polynomial D i) e (k * i + e))

theorem mem_valuation_refinement {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (deriv_eq_sum_of_weighted_sum fun _ => S).1)
    (hx : ∀ v, x ∈ (NumberFieldGenerationBounds.exists_unimodular_of_eval_independent (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (exists_ring_maps_with_nilpotent_images D S i e).1 := by
  refine mem_matrix_preimage_iff.2 ⟨PolynomialMatrixAction.mem_iinf_iff.2 fun v => ?_, arithmetic_action_mem_constant_family _ hS⟩
  refine NumberFieldGenerationBounds.polynomial_matrix_degree_bound_3 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (indexed_matrix_polynomial D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := nat_degree_row_product_le D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, NumberFieldGenerationBounds.degree_mul_lt hd (NumberFieldGenerationBounds.row_polynomial_pow_degree_lt (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, indexed_matrix_polynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), NumberFieldGenerationBounds.is_transcendence_basis_sum_elim]
    ring

variable [Infinite K]

theorem exists_between_not_mem : ∃ s : K, ∀ v, (matrix_row_polynomial (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, matrix_row_polynomial (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [matrix_row_polynomial, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem refinement_measure_le_sum (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    eta_100 (exists_ring_maps_with_nilpotent_images D S i e) ≤ ∑ r ∈ Finset.range e, eta_100 (M := M) (S ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_between_not_mem D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.uniform_polynomial_criterion (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data_1.polynomial_expression_bound_map_of_monomials] at h
    simp only [matrix_row_polynomial, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := nat_degree_le_mul D i
  refine (invariant_family_rank_sum hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : rectangular_polynomial_matrix (indexed_matrix_polynomial D i) (e + 1) (k * i + e + 1) * linear_form_mul_matrix 1 (-s) e =
        linear_form_mul_matrix 1 (-s) (k * i + e) * rectangular_polynomial_matrix (indexed_matrix_polynomial D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [affine_matrix_eq_coeff_matrix, NumberFieldGenerationBounds.coefficient_matrix_eq_mul_left]
      rw [NumberFieldGenerationBounds.truncated_matrix_mul _ _ _ fun j hj => NumberFieldGenerationBounds.degree_mul_lt h₁ (NumberFieldGenerationBounds.degree_x_pow_lt hj) le_rfl,
        NumberFieldGenerationBounds.truncated_matrix_mul _ _ _ fun j hj => NumberFieldGenerationBounds.degree_mul_lt hd (NumberFieldGenerationBounds.degree_x_pow_lt hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (indexed_matrix_polynomial D i)]
    intro x hx
    have hx' : arithmeticAction_1 M.W (linear_form_mul_matrix 1 (-s) (k * i + e)) (arithmeticAction_1 M.W (rectangular_polynomial_matrix (indexed_matrix_polynomial D i) e (k * i + e)) x) ∈
        (D.map_111 (k * i + e + 1) ⊓ deriv_eq_sum_of_weighted_sum fun _ => S).1 := by
      rw [matrix_action_comp_1, ← comm, ← matrix_action_comp_1]
      exact hx
    exact ⟨(D.pullback_degree_filtration_eq (α := 1) (β := -s) hoff _).le hx'.1, (Inv_100.saturated_constant_sum S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.model_at_level (k * i + r + 1)).log_quadratic_bound (SaturatedSiegelFamilyData.const S)
    have h₁ : (exists_ring_maps_with_nilpotent_images D S i (r + 1)).map (binary_monomial_row (s, 1) (r + 1)) ≤ 𝔟.exi_113 (s, 1) := by
      have hc : (indexed_matrix_polynomial D i).eval s ≠ 0 := by
        rw [indexed_matrix_polynomial, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← map_unit_smul hc.isUnit, ← monomial_row_mul_coefficient_matrix s (e' := k * i + (r + 1)) (by omega), ← int_102.Sub.ring_map_comp_compatible]
      refine le_iSup_of_le (k * i + r + 1) (map_monomial_1 _ ((map_comap_le_1 _ _).trans ?_))
      exact inf_le_inf_right _ (D.degree_piece_le_of_le le_rfl)
    have h₂ : 𝔟.exi_113 p ≤ S ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - (k * i + r : ℕ)) := by
      refine le_inf ((SaturatedSiegelFamilyData.fiber_bound_mono (fun _ => inf_le_right) p).trans_eq (SaturatedSiegelFamilyData.const_fiber S p)) ?_
      have : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data_1.binary_monomial_pushforward, this]
      exact SaturatedSiegelFamilyData.fiber_bound_mono (fun _ => inf_le_left) p
    exact (ratio_multiplier_mono h₁).trans (((𝔟.fiber_rank_eq hs₀).trans (𝔟.fiber_rank_eq hp).symm).trans_le (ratio_multiplier_mono h₂))

end ProjectiveResidueMatrices
end Ari_102.weighted_atlas_transform
