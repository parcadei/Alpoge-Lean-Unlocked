module
public import P.FieldRangeLeOfRatiosGenerate_M97185
public import P.WeightedMatrixConditionResidue_M40657
public import P.ProjectiveMatrixPolynomialCriterion_M05145
public import P.OnePointFactorNeZero_M36251
public import P.MapToResidueFieldSmul_M56492
public import P.ResidueMapPreservesInvariants_M93060
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.EqOfRatioCoordinates_M20194
public import P.PairingSingletonEqIntegral_M94734

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction.NumberFieldIntegration_4

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125 com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

theorem quadratic_error_comparison {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (h_mem_1609 : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp h_mem_1609
  have h_loc_23074 : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg h_loc_23074 (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 h_loc_23074
  have h_loc_3471 : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_3471 ht) (sq_nonneg a)
  linarith

theorem inverse_power_error_bounds {β a T : ℝ} (hβ : 0 < β) (h_mem_1336 : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ h_mem_1336
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_loc_102 : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have h_loc_20732 : β / T ^ 9 ≤ a * u / 100 := by
    rw [h_loc_102, div_le_div_iff₀ adj_101 (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul h_mem_1336 hT (by norm_num) ha.le
    nlinarith
  have h_loc_18083 : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have h_ne_zero_489 : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h_ne_zero_489 (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

theorem residue_swap_neighborhood_estimate {Or : ℝ}
    (hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → S.res.valuation_neighborhood_condition D.cur.D.exi_107 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ))
      D.integer_index_set.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.integer_index_set.fin_100) :
    t * isi_100 (S.dist_le_of_rare_residue_error x) ^ 2 - t * (isi_100 (S.dist_le_of_rare_residue_error x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.integer_index_set.fin_100 ^ 2) ≤
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • S.dist_le_of_rare_residue_error x) D.coordinate_derivation := by
  have hβ : 0 < g.β := g.beta_condition
  have h_measurable_7 : 0 < D.integer_index_set.fin_100 := lt_of_lt_of_le hβ D.integer_index_set.beta_le_mul
  have ha₀ : ((D.integer_index_set.fin_100.toNNReal : ℝ≥0) : ℝ) = D.integer_index_set.fin_100 := Real.coe_toNNReal _ h_measurable_7.le
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have val_151 : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast val_151)
  have h_loc_23798 : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set exists_congruent_lift_of_small_coordinates : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have dif_105 : exists_congruent_lift_of_small_coordinates.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : exists_congruent_lift_of_small_coordinates.map p.1.ι = projective_point_matrix (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, projective_point_matrix]
  have hz : matrix_coordinate_pair (toF exists_congruent_lift_of_small_coordinates : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, matrix_coordinate_pair, toF]
  have hoff : D.cur.D.uniform_polynomial_criterion (matrix_coordinate_pair (toF exists_congruent_lift_of_small_coordinates : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, D.cur.hg v, toF, weighted_incidence_operator]
  have hR : ∀ v, D.cur.D.R v ≤ D.integer_index_set.R₀ := fun v => (D.cur.hR v).le
  have tangent_size_one_of_height_axioms : 2 * (D.integer_index_set.R₀ + 3) ≤ max (2 * (D.integer_index_set.R₀ + 3)) (2 * ultrascale_ball_index sc g) := le_max_left _ _
  have rat_norm_inv_two_le_one : 2 * ultrascale_ball_index sc g ≤ max (2 * (D.integer_index_set.R₀ + 3)) (2 * ultrascale_ball_index sc g) := le_max_right _ _
  have h_le_5982 : t ≤ D.integer_index_set.fin_100.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := S.res.projective_matrix_polynomial_criterion (Φ := S.dist_le_of_rare_residue_error x) D.cur.D hk hR D.integer_index_set.fin_100.toNNReal dif_105 hgx hoff tangent_size_one_of_height_axioms
    (hOr _ rat_norm_inv_two_le_one) le_rfl h_le_5982
  have hf : D.cur.D.exi_107.exi_113 (matrix_coordinate_pair (toF exists_congruent_lift_of_small_coordinates : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.exi_107.exi_113 (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      com_125.fiber_invariant_smul D.cur.D _ (by norm_num)]
  have eva_108 : ((1 : L), (0 : L)) ≠ 0 := by simp
  have h_loc_11213 : isi_100 (S.res.transcendental_parameter_1 D.cur.D.exi_107) = isi_100 (D.cur.D.exi_107.exi_113 (1, 0)) := S.res.pair_local_tests _ eva_108
  rw [hf, h_loc_11213, ha₀] at key
  have hinf := D.cur.fiber_eq_1 x hx
  have h_loc_21451 := D.cur.mean (1, 0) eva_108
  have h_loc_15953 : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have exists_normalized_moment_derivative : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.exi_107.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) ≤
      g.β / sc.T ^ 100 := by
    rw [MetricCone.dist_smul_smul, h_loc_15953, dist_comm, Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.dist_normalized_eq_abs_shift, inv_mul_le_iff₀ h_loc_23798]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := h_loc_21451
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0)) (D.integer_index_set.fin_100.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.exi_107.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) (D.integer_index_set.fin_100.toNNReal • x)
    linarith
  have he1 : dist (S.res.map_105 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0))) (D.integer_index_set.fin_100.toNNReal • S.dist_le_of_rare_residue_error x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.integer_index_set.fin_100.toNNReal • S.dist_le_of_rare_residue_error x = S.res.map_105 (D.integer_index_set.fin_100.toNNReal • x) :=
      (S.res.map_to_residue_field_smul_2 _ _).symm
    rw [hs]
    exact (S.res.dist_residue_map_le_1 _ _).trans hd
  have hx0 : isi_100 x = isi_100 (S.dist_le_of_rare_residue_error x) := (S.res.residue_map_preserves_invariants x).2.symm
  have h_mem_1609 : |isi_100 (D.cur.D.exi_107.exi_113 (1, 0)) / D.cur.k - D.integer_index_set.fin_100 * isi_100 (S.dist_le_of_rare_residue_error x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0)) (D.integer_index_set.fin_100.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0)) 0 = isi_100 (D.cur.D.exi_107.exi_113 (1, 0)) / D.cur.k := by
      change isi_100 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.exi_107.exi_113 (1, 0)) = _
      rw [MetricCone.gauss_valuation_smul, h_loc_15953]; ring
    have e2 : dist (D.integer_index_set.fin_100.toNNReal • x) 0 = D.integer_index_set.fin_100 * isi_100 (S.dist_le_of_rare_residue_error x) := by
      change isi_100 (D.integer_index_set.fin_100.toNNReal • x) = _
      rw [MetricCone.gauss_valuation_smul, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := inverse_power_error_bounds hβ D.integer_index_set.beta_le_mul hT
  refine le_trans ?_ key
  exact quadratic_error_comparison t.2 h_measurable_7 h_loc_23798 (matrix_norm_nonneg _) (matrix_norm_nonneg _) h_mem_1609 he1 h1 h2

end ExtendedRiemannHypothesis_1.GaloisAction.NumberFieldIntegration_4
