module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.ProjectiveMatrixPolynomialCriterion_M05145
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492
public import P.PairingSingletonEqIntegral_M94734

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction.ArithmeticDensity_1

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125 com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

theorem fiber_statistic_smul_invariant {K : Type} [Field K] {M : Fin_101.{0} K} (h : FixedPairDecomposition M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.exi_113 (a • q) = h.exi_113 q := by
  apply Mri_100.ext
  funext b
  simp only [weighted_atlas_transform.FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact weighted_atlas_transform.SaturatedSiegelFamilyData.polynomial_criterion_smul _ q ha

theorem quadratic_error_identity (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem valuation_bound_after_index_swap {Or : ℝ}
    (hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → S.res.valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ))
      D.integer_index_set.V x) :
    dist (D.coordinate_derivation.exi_113 OnePoint.infty) (S.dist_le_of_rare_residue_error x) ≤ D.residue_measure_scale + √(2 * Or / D.cur.k) / D.integer_index_set.fin_100 := by
  set Z := S.res with int_109
  set h := D.cur.D.exi_107 with hh
  set k := D.cur.k with h_arg_1200
  set a : ℝ≥0 := D.integer_index_set.fin_100.toNNReal with h_loc_17518
  have hβ := g.beta_condition
  have h_measurable_7 : g.β ≤ D.integer_index_set.fin_100 := D.integer_index_set.beta_le_mul
  have h_le_7560 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ h_measurable_7
  have h_mem_925 : (a : ℝ) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_le_7560.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, h_mem_925]; exact h_le_7560
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [h_arg_1200, D.cur.hk]
    exact_mod_cast h2
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set polynomial_size_bound_5 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with h_le_8841
  have h_lt_1143 : polynomial_size_bound_5.det = 1 := by simp [h_le_8841, Matrix.det_fin_two]
  have hgx : polynomial_size_bound_5.map p.1.ι = projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_le_8841, projective_point_matrix]
  have house_zero_2 : matrix_coordinate_pair (toF polynomial_size_bound_5 : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [h_le_8841, matrix_coordinate_pair, toF]
  have hoff : D.cur.D.uniform_polynomial_criterion (matrix_coordinate_pair (toF polynomial_size_bound_5 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [house_zero_2]
    refine ⟨by simp, fun v => ?_⟩
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, D.cur.hg v, weighted_incidence_operator, toF]
  have hlo_133 : h.exi_113 (matrix_coordinate_pair (toF polynomial_size_bound_5 : Matrix (Fin 2) (Fin 2) L)) = h.exi_113 (1, 0) := by
    rw [house_zero_2]; exact fiber_statistic_smul_invariant h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.integer_index_set.R₀ := fun v => (D.cur.hR v).le
  have h_le_1343 : Z.valuation_neighborhood_condition h OnePoint.infty (max (2 * (D.integer_index_set.R₀ + 3)) (2 * ultrascale_ball_index sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.exi_113 (1, 0) with hu
  set Φ := a⁻¹ • Z.map_105 u with hΦ
  have h_loc_9735 : a • Φ = Z.map_105 u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.map_105 ((k : ℝ≥0)⁻¹ • h.exi_113 (matrix_coordinate_pair (toF polynomial_size_bound_5 : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [hlo_133, h_loc_9735, dist_self]
  have key := GradedCoefficientSystem.projective_matrix_lift_bound Z D.cur.D valuation_condition_of_analytic_hypotheses hR ha h_lt_1143 hgx hoff (le_max_left _ _) h_le_1343 he
  rw [hlo_133] at key
  have h_loc_23486 : isi_100 Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * isi_100 (h.exi_113 (1, 0))) := by
    rw [hΦ, MetricCone.gauss_valuation_smul, (GradedCoefficientSystem.residue_map_preserves_invariants Z u).2, hu, MetricCone.gauss_valuation_smul]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_2655 : isi_100 (Z.scaled_filtration_equivariant_le h k a) = isi_100 (h.exi_113 (1, 0)) / ((k : ℝ) * a) := by
    rw [GradedCoefficientSystem.normalized_parameter_norm, GradedCoefficientSystem.pair_local_tests Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [h_loc_23486, h_le_2655] at key
  have commutator_of_weight_vector : dist ((Z.scaled_filtration_equivariant_le h k a).exi_113 OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (quadratic_error_identity (a : ℝ) (k : ℝ) (isi_100 (h.exi_113 (1, 0))) Or (isi_100 (Z.transcendental_parameter_1 h))
      (NNReal.coe_pos.2 ha).ne' h_lt_380.ne'))
  have exists_normalized_moment_derivative : dist ((Z.scaled_filtration_equivariant_le h k a).exi_113 OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.scaled_filtration_equivariant_le h k a).exi_113 OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt commutator_of_weight_vector
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.fiber_eq_1 x hx
  have h_loc_21451 : |(h.exi_113 (1, 0)).mul_volume_ball_le_lintegral_of_circle_average| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have h_mem_2130 : dist u ((k : ℝ≥0)⁻¹ • (h.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) = (k : ℝ)⁻¹ * |(h.exi_113 (1, 0)).mul_volume_ball_le_lintegral_of_circle_average| := by
    rw [hu, MetricCone.dist_smul_smul, dist_comm, SiegelGeneratorStep.dist_normalized_eq_abs_shift]
    simp
  have adj_101 : 0 < sc.T := by linarith
  have h_le_889 : 0 < sc.T ^ 9 := pow_pos adj_101 9
  have h_loc_22210 : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_24253 : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.exi_113 (1, 0)).mul_volume_ball_le_lintegral_of_circle_average| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.exi_113 (1, 0)).mul_volume_ball_le_lintegral_of_circle_average| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left h_loc_21451 (inv_nonneg.2 h_lt_380.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le h_le_889 h_loc_22210
    rw [h_mem_2130] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have has_deriv_at_linear_mul_difference : dist Φ (Z.map_105 x) ≤ D.residue_measure_scale := by
    have h1 : (a : ℝ) * dist Φ (Z.map_105 x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← MetricCone.dist_smul_smul, h_loc_9735, ← GradedCoefficientSystem.map_to_residue_field_smul_2]
      exact (GradedCoefficientSystem.dist_residue_map_le_1 Z _ _).trans h_loc_24253
    have h2 : (a : ℝ) * dist Φ (Z.map_105 x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [h_mem_925]; linarith) h_le_889.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold ResidueMeasureParameters.residue_measure_scale
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 h_le_889
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.coordinate_derivation = Z.scaled_filtration_equivariant_le h k a := rfl
  have h_loc_10644 : S.dist_le_of_rare_residue_error x = Z.map_105 x := rfl
  rw [hξ, h_loc_10644, ← h_mem_925]
  calc dist ((Z.scaled_filtration_equivariant_le h k a).exi_113 OnePoint.infty) (Z.map_105 x)
      ≤ dist ((Z.scaled_filtration_equivariant_le h k a).exi_113 OnePoint.infty) Φ + dist Φ (Z.map_105 x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.residue_measure_scale := add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference
    _ = D.residue_measure_scale + √(2 * Or / k) / a := add_comm _ _

end ExtendedRiemannHypothesis_1.GaloisAction.ArithmeticDensity_1
