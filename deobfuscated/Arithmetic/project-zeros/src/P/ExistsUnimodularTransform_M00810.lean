module

public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.OnePointFactorNeZero_M86677
public import P.PrimeIdealExtensionStep_M93096
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.SubspaceBoundOfTrivialKernel_M29584
public import P.ResidueCongrMul_M85138
public import P.ValuationBoundOfDerivationStability_M47497
public import P.MatrixRowPowerShift_M73053

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20

open Ari_102

namespace NumberFieldMeasure_17

section DifferentialExactness
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem exists_unimodular_transform {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent U e ≤ weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent U' e := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  simp only [weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent] at hx ⊢
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx ⊢
  exact fun j => int_102.Sub.le_iff_pointwise.mp (hU j) (hx j)

theorem ideal_extension_step_mono (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step g U e ≤ weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step g U' e :=
  int_102.Sub.map_monomial_1 _ (exists_unimodular_transform hU e)

theorem ideal_extension_step_top {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [int_102.Sub.le_iff_pointwise]
    intro x _
    simp only [weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent]
    rw [weighted_atlas_transform.mem_coordinate_product_iff]
    intro j
    rw [int_102.Sub.top_carrier]
    exact Submodule.mem_top
  show (weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent _ e).map (weighted_atlas_transform.symmetric_power_matrix g e) = ⊤
  rw [hf, weighted_atlas_transform.PolynomialMatrix_10.map_symmetric_power_eq_inverse_image hg, int_102.Sub.matrix_comap_top]

theorem polynomial_lift_eq_bot {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent U q = ⊥ := by
  apply le_bot_iff.mp
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  simp only [weighted_atlas_transform.PolynomialMatrices_2.exists_unimodular_of_eval_independent] at hx
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx
  rw [int_102.Sub.bot_val, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, int_102.Sub.bot_val, Submodule.mem_bot] at this
  exact congrFun this ()

theorem coefficient_matrix_map {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (weighted_atlas_transform.rectangular_polynomial_matrix (weighted_atlas_transform.matrix_row_polynomial g 0 ^ m * Q) e e'') ≤ weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step g U e'' := by
  rw [← weighted_atlas_transform.PolynomialMatrixAction.polynomial_coefficient_matrix_mul (weighted_atlas_transform.matrix_row_polynomial g 0 ^ m) hQ e'', ← int_102.Sub.ring_map_comp_compatible]
  refine (int_102.Sub.map_monomial_1 _ le_top).trans ?_
  rw [int_102.Sub.map_le_iff_le_comap_2, com_125.matrix_row_power_shift hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, ideal_extension_step_top hg]

theorem mul_vec_eq_zero_of_triangular {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : arithmeticAction_1 M.W B x = 0) : x = 0 := by
  have dif_105 : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = arithmeticAction_1 M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B dif_105, one_matrix_action]
    _ = 0 := by rw [matrix_mul_action_eq_comp_apply, hx, map_zero]

theorem block_action_kernel_trivial {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, arithmeticAction_1 M.W (weighted_atlas_transform.induced_rectangular_matrix (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, exists_det_difference_representation⟩ := weighted_atlas_transform.distinct_transform_block_matrix (M := M) g hg exists_uniform_weight_relation (fun _ => q) 0
  have blo_104 : arithmeticAction_1 M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      weighted_atlas_transform.induced_rectangular_matrix (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [binary_map_apply_eq_sum, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ exists_det_difference_representation (int_102.Sub.mem_matrix_preimage_iff.mpr (by rw [int_102.Sub.bot_val, Submodule.mem_bot]; exact blo_104))
  rw [int_102.Sub.variable_pow_eq_sum_iff_map] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [binary_map_apply_eq_sum]

end DifferentialExactness

end NumberFieldMeasure_17

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20
