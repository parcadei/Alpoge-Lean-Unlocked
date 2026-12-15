module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.IndexedPresentationEstimate_M11065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem weighted_fiber_estimate_add (ω : indexed_polynomial_family_parameter_condition) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.WeightedFiberEstimate x R B e)
    (hy : w.WeightedFiberEstimate y R' B' e') :
    w.WeightedFiberEstimate (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, wed_100, h_loc_17015⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, h_lt_573, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu wed_100
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add h_lt_573 (dist_translate_scaled_sum _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem scale_error_le_half_inv {T : ℝ} (hT : 100 ≤ T) : int_to_lex_product (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have adj_101 : 0 < T := by linarith
  unfold int_to_lex_product
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul adj_101.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have spe_100 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have finite_prime_condition_of_max_valuation_diff : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [spe_100, finite_prime_condition_of_max_valuation_diff]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem invariant_pair_uniformization_estimate {sc : RationalUltrascale} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {h_loc_10924 h_loc_682 : ℕ} [NeZero h_loc_10924] [NeZero h_loc_682]
    {a c : ℕ → ℝ → ℝ≥0} (ExtendedLieSubalgebraData : w.InvariantPairApproximation sc h_loc_10924 a) (real_coordinate_matrix_1 : w.InvariantPairApproximation sc h_loc_682 c) {B : characteristic_locus → ZMod h_loc_10924} {V : characteristic_locus → ZMod h_loc_682}
    (hB : siegel_uniformization_1 B) (hV : siegel_uniformization_1 V) :
    sc.ω.hol_101 (3 / sc.T) fun P =>
      ∀ E F : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E → siegel_uniformization_1 F →
        thi_100 (fun o => E o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        thi_100 (fun o => F o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.map_105 P (ExtendedLieSubalgebraData.Y B ⊞₂ real_coordinate_matrix_1.Y V)) (w.con_100 P sc.n a E ⊞₂ w.con_100 P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have hG : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_lt_227 : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ adj_101]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ adj_101.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.tau_eq_1]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one h_lt_227.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_loc_19448 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.exists_computable_growth_exponent P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ h_ne_zero_368]
    have := h_loc_19448 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.exists_computable_growth_exponent P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_bound_eq
  obtain ⟨h_arg_3941, h_arg_8687⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w ExtendedLieSubalgebraData.toEquivariantApproximation ExtendedLieSubalgebraData.concatenate_intervals ExtendedLieSubalgebraData.le_one hτ' hτ2 (hq h_loc_10924 ExtendedLieSubalgebraData.hat) hh
  obtain ⟨h_arg_3731, h_arg_3863⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w real_coordinate_matrix_1.toEquivariantApproximation real_coordinate_matrix_1.concatenate_intervals real_coordinate_matrix_1.le_one hτ' hτ2 (hq h_loc_682 real_coordinate_matrix_1.hat) hh
  have h_le_3333 := h_arg_3941.names B hB
  have h_loc_11452 := h_arg_3731.names V hV
  rw [h_arg_8687] at h_le_3333
  rw [h_arg_3863] at h_loc_11452
  obtain ⟨yx, hyx, hdx⟩ := ExtendedLieSubalgebraData.approx B hB
  obtain ⟨analytic_jet_coordinates, h_loc_7969, hdy⟩ := real_coordinate_matrix_1.approx V hV
  set S := sc.G * sc.T ^ 2 with h_loc_17124
  have polynomial_relation_iff : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have hne_106 : 0 ≤ sc.G := by linarith
  have h_loc_5913 : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left polynomial_relation_iff hne_106
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have h_le_6322 : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_loc_17124]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.bound_trans_eq]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, h_loc_22551⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates sc.ω hS le_rfl hδ1 h_le_6322 h_le_6322 h_le_6322 h_le_6322 hΛ hyx h_loc_7969
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ adj_101.ne'
    nlinarith
  have hk := scale_error_le_half_inv hT
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_le_3333 h_loc_11452) h_loc_22551
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, coordinate_height_bound_one, -⟩ E F hE hF h_loc_16582 h_loc_15404
  have hxE := hx E ⟨hE, h_loc_16582⟩
  have definable_irreducible_chart_criterion := hy F ⟨hF, h_loc_15404⟩
  have d1 : dist (w.A.map_105 P (ExtendedLieSubalgebraData.Y B ⊞₂ real_coordinate_matrix_1.Y V)) (w.A.map_105 P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.dist_residue_map_le_1 P _ _).trans ?_
    calc dist (ExtendedLieSubalgebraData.Y B ⊞₂ real_coordinate_matrix_1.Y V) z ≤ dist (ExtendedLieSubalgebraData.Y B ⊞₂ real_coordinate_matrix_1.Y V) (yx ⊞₂ analytic_jet_coordinates) + dist (yx ⊞₂ analytic_jet_coordinates) z :=
          dist_triangle _ _ _
      _ ≤ (dist (ExtendedLieSubalgebraData.Y B) yx + dist (real_coordinate_matrix_1.Y V) analytic_jet_coordinates) + 1 / S := by
          refine add_le_add (dist_translate_scaled_sum _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (ExtendedLieSubalgebraData.Y B), dist_comm (real_coordinate_matrix_1.Y V)]; linarith
  have d3 : dist (w.A.map_105 P yx ⊞₂ w.A.map_105 P analytic_jet_coordinates) (w.A.map_105 P (ExtendedLieSubalgebraData.Y B) ⊞₂ w.A.map_105 P (real_coordinate_matrix_1.Y V)) ≤
      sc.e + sc.e :=
    (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ((w.dist_residue_map_le_1 P _ _).trans hdx) ((w.dist_residue_map_le_1 P _ _).trans hdy))
  have analytic_complexity_bound : dist (w.A.map_105 P (ExtendedLieSubalgebraData.Y B) ⊞₂ w.A.map_105 P (real_coordinate_matrix_1.Y V)) (w.con_100 P sc.n a E ⊞₂ w.con_100 P sc.n c F) ≤
      (sc.e + 4 * int_to_lex_product (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * int_to_lex_product (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (dist_translate_scaled_sum _ _ _ _).trans (add_le_add hxE definable_irreducible_chart_criterion)
  have d := dist_triangle4 (w.A.map_105 P (ExtendedLieSubalgebraData.Y B ⊞₂ real_coordinate_matrix_1.Y V)) (w.A.map_105 P z)
    (w.A.map_105 P yx ⊞₂ w.A.map_105 P analytic_jet_coordinates) (w.con_100 P sc.n a E ⊞₂ w.con_100 P sc.n c F)
  have h_loc_793 := dist_triangle (w.A.map_105 P yx ⊞₂ w.A.map_105 P analytic_jet_coordinates)
    (w.A.map_105 P (ExtendedLieSubalgebraData.Y B) ⊞₂ w.A.map_105 P (real_coordinate_matrix_1.Y V)) (w.con_100 P sc.n a E ⊞₂ w.con_100 P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration
