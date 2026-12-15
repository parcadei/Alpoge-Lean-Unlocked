module
public import P.CoordinateLiftMulVec_M26214
public import P.ResidueCongrMul_M85138
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.SubspaceBoundOfTrivialKernel_M29584

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberRingArithmetic

open Ari_102 com_125 com_125.Field MetricCone

theorem sum_coeff_mul_eq_coeff_mul {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coeff_matrix_mul_coeff_matrix {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    weighted_atlas_transform.rectangular_polynomial_matrix Q n n * weighted_atlas_transform.rectangular_polynomial_matrix R n n = weighted_atlas_transform.rectangular_polynomial_matrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, weighted_atlas_transform.rectangular_polynomial_matrix]
  rw [sum_coeff_mul_eq_coeff_mul Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem exists_coefficient_matrix_right_inverse {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], weighted_atlas_transform.rectangular_polynomial_matrix Q n n * weighted_atlas_transform.rectangular_polynomial_matrix R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [coeff_matrix_mul_coeff_matrix]
  have one_sub_commutes_ad : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [weighted_atlas_transform.rectangular_polynomial_matrix, Matrix.one_apply]
  rw [one_sub_commutes_ad, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def eval_sum_elim_eq_algebra_map_mul (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem block_diagonal_mul_2 (f g : Fin k → Matrix (Fin m) (Fin m) L) : eval_sum_elim_eq_algebra_map_mul f * eval_sum_elim_eq_algebra_map_mul g = eval_sum_elim_eq_algebra_map_mul fun v => f v * g v := by
  ext p p'
  simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem block_det_one : eval_sum_elim_eq_algebra_map_mul (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem map_valuation_determinant (E : h.IntegralUnimodularLifts k) (b : ℕ) :
    (ValuationMatrixPolynomials.unimodular_block_matrix E b).map (algebraMap (𝓞 L) L) =
      eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix ((ValuationMatrixPolynomials.coordinate_lift_mul_vec E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [ValuationMatrixPolynomials.unimodular_block_matrix, eval_sum_elim_eq_algebra_map_mul, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [weighted_atlas_transform.rectangular_polynomial_matrix, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem coefficient_matrix_valuation (E : h.IntegralUnimodularLifts k) (b : ℕ) :
    (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) =
      eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix ((ValuationMatrixPolynomials.coordinate_lift_mul_vec E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, ValuationMatrixPolynomials.matrix_factorization, map_valuation_determinant]

theorem siegel_geometry_comparison (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    int_102.Sub.map (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) (siegel_geometry_of_analytic_data h z b) ≤ siegel_geometry_of_analytic_data h z b := by
  rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff]
  unfold siegel_geometry_of_analytic_data at hx ⊢
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx ⊢
  intro p
  rw [binary_map_apply_eq_sum]
  have e : (fun _ : Unit => ∑ p', (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact int_102.Sub.le_iff_pointwise.mp hle (hx p')
  · have h0 : (eval_sum_elim_eq_algebra_map_mul fun v => weighted_atlas_transform.rectangular_polynomial_matrix (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, weighted_atlas_transform.rectangular_polynomial_matrix]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem coordinate_matrix_product (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (b : ℕ) :
    int_102.Sub.map ((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L)) (siegel_geometry_of_analytic_data h z b) ≤ siegel_geometry_of_analytic_data h z b := by
  rw [coefficient_matrix_valuation]
  exact siegel_geometry_comparison z b _

theorem det_realization_ne_zero (E : h.IntegralUnimodularLifts k) (b : ℕ) :
    ((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => exists_coefficient_matrix_right_inverse ((ValuationMatrixPolynomials.coordinate_lift_mul_vec E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ValuationMatrixPolynomials.coordinate_constant_coeff_ne_zero E b v))
    (2 * b)
  have h1 : (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) *
        eval_sum_elim_eq_algebra_map_mul (fun v => weighted_atlas_transform.rectangular_polynomial_matrix (R v) (2 * b) (2 * b)) = 1 := by
    rw [coefficient_matrix_valuation, block_diagonal_mul_2]
    simp only [hR]
    exact block_det_one
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem map_eq_of_map_le {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : int_102.Sub.map t X ≤ X) : int_102.Sub.map t X = X := by
  refine weighted_atlas_transform.PolynomialMatrixAction.eq_of_rank_le hX ?_
  rw [weighted_atlas_transform.PolynomialMatrixAction.subspace_bound_of_trivial_kernel (weighted_atlas_transform.PolynomialMatrixAction.invertible_matrix_map_bot ht)]

theorem constant_coeff_map_ne_zero (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) :
    algebraMap (𝓞 L) L ((exists_germ_action_hom E).coeff 0) ≠ 0 := by
  have hc : (exists_germ_action_hom E).coeff 0 = ∏ v, E.exists_factorial_unit_threshold_of_std v 0 1 := by
    simp [exists_germ_action_hom, exists_monic_annihilator_of_commute, weighted_atlas_transform.matrix_row_polynomial, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have wed_100 := h₀.2 v
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, mul_zero, mul_one, zero_add] at wed_100
  rw [E.cast v] at wed_100
  simpa only [toF, Matrix.map_apply] using wed_100

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberRingArithmetic
