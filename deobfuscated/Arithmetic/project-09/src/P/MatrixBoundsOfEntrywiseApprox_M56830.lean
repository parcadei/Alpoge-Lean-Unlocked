module

public import P.DegreeNonnegOfRankZero_M60457
public import P.IntegralBlockFormInjective_M84051
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
abbrev local_approximation_bound := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def SquareCornerBounds (w w' : S.local_approximation_bound) : Prop := (fun p => dist (w p) (w' p)) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.local_approximation_bound}

private theorem prime_scale_tendsto_at_top : Tendsto (fun p => (S.lam p.1 : ℝ)) R.prime_scale_filter atTop := (RealScaleEstimates.tendsto_lambda_at_top_1 S).comp R.tendsto_fst_ultrafilter
private theorem constant_little_o_prime_scale (c : ℝ) : (fun _ => c) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp prime_scale_tendsto_at_top))
private theorem square_corner_bounds_of_eventual_dist_le {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.prime_scale_filter, dist (w p) (w' p) ≤ e p) : S.SquareCornerBounds w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_div_prime_scale {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.prime_scale_filter (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.prime_scale_filter (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem SquareCornerBounds.symm (h : S.SquareCornerBounds w w') : S.SquareCornerBounds w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem SquareCornerBounds.trans (h : S.SquareCornerBounds w w') (h' : S.SquareCornerBounds w' w'') : S.SquareCornerBounds w w'' :=
  square_corner_bounds_of_eventual_dist_le (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem square_corner_bounds_of_eventually_eq (h : ∀ᶠ p in R.prime_scale_filter, w p = w' p) : S.SquareCornerBounds w w' :=
  square_corner_bounds_of_eventual_dist_le (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem compatible_residues_of_limit {y} (h : S.SubmoduleLimitModel y x.1) : S.CompatibleValuationFamily x fun p => S.A.map_105 p.2 (y p.1) :=
  ⟨y, h, square_corner_bounds_of_eventually_eq (.of_forall fun _ => rfl)⟩
private theorem CompatibleValuationFamily.square_corner_bounds_of_compatibility {y} (h : S.CompatibleValuationFamily x w) (hy : S.SubmoduleLimitModel y x.1) : S.SquareCornerBounds (fun p => S.A.map_105 p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := RealScaleEstimates.little_o_of_div_tendsto_zero S (dist_self x.1 ▸ SubmoduleLimitModel.tendsto_dist_lift hy hy')
  refine SquareCornerBounds.trans (square_corner_bounds_of_eventual_dist_le (close.comp_tendsto R.tendsto_fst_ultrafilter) (.of_forall fun p => ?_)) e
  simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le p.2).dist_le_mul (y p.1) (y' p.1)
theorem CompatibleValuationFamily.mab_100 (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily x w') : S.SquareCornerBounds w w' :=
  (h.square_corner_bounds_of_compatibility (S.rep_limit_model x)).symm.trans (h'.square_corner_bounds_of_compatibility (S.rep_limit_model x))
theorem CompatibleValuationFamily.congr (h : S.CompatibleValuationFamily x w) (e : S.SquareCornerBounds w w') : S.CompatibleValuationFamily x w' :=
  h.imp fun _ hy => ⟨hy.1, SquareCornerBounds.trans hy.2 e⟩

private theorem sum_gradient_mul_log_prime_le {y y' : S.A.M.F} {ρ : ℕ} (exists_map_of_commuting_action : S.A.type_a_weight_parity_condition y) (h_loc_5030 : S.A.type_a_weight_parity_condition y') (hy : weighted_atlas_transform.is_bounded_integral_filtration y ρ)
    (hy' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.homogeneous_gradient_estimate P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have relation_term_weight := scale_radius_one_iff.2 hy
  have h_loc_22242 := scale_radius_one_iff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one exists_map_of_commuting_action h_loc_5030 relation_term_weight h_loc_22242
  have part := (S.d.summable_log_prime_weights one_pos exists_map_of_commuting_action h_loc_5030 relation_term_weight h_loc_22242).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have height_margin_inequality := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [SubspaceDegree.profile_distance, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box h_loc_5030)]
theorem exists_bounded_integral_approximation {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ S.A.type_a_weight_parity_condition (y' i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.prime_scale_filter, S.A.homogeneous_gradient_estimate p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.map_105 p.2 (y p.1 ⊞₂ y' p.1)) (S.A.map_105 p.2 (y p.1) ⊞₂ S.A.map_105 p.2 (y' p.1)) ≤ 1 := by
  have top := R.blo_104.mono_left R.hU
  have small := R.eventually_le_inv_scale_sq (fun i P => S.A.homogeneous_gradient_estimate P (y i) (y' i))
    (.of_forall fun i P => DenseRationalPlaceSystem.scale_expression_nonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨exists_map_of_commuting_action, h_loc_5030, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_gradient_mul_log_prime_le exists_map_of_commuting_action h_loc_5030 hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendsto_fst_ultrafilter.eventually h, R.tendsto_fst_ultrafilter.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨exists_map_of_commuting_action, h_loc_5030, hy, hy', _, range, _⟩ exi_138
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.gradient_square_bound one_pos exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 hy) (scale_radius_one_iff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact DenseRationalPlaceSystem.scale_expression_nonneg _ _ _
    _ = 1 := by field_simp

private theorem eventually_le_scale_of_is_big_o {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.blo_104.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, RealScaleEstimates.eventually_one_le_scale R] with i hi exi_138 one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right exi_138 pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem SmallRangeSequence.prime_parameter_growth_bound {y} (h : S.SmallRangeSequence y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, eventually_le_scale_of_is_big_o (RealScaleEstimates.lambda_is_big_o_tenth S), eventually_le_scale_of_is_big_o ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left C),
    RealScaleEstimates.eventually_one_le_scale R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem SmallRangeSequence.exists_common_small_range_bound {y y'} (h : S.SmallRangeSequence y) (h' : S.SmallRangeSequence y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ S.A.type_a_weight_parity_condition (y' i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, scaled_pair_sum, hρ⟩ := h.range
  obtain ⟨ρ', extend_pair_index, h_loc_17569⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [eventually_le_scale_of_is_big_o ((hρ.add h_loc_17569).add (RealScaleEstimates.const_is_big_o_tenth_power R 1)), h.prime_parameter_growth_bound, h'.prime_parameter_growth_bound] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (scaled_pair_sum i).mono (by omega), (extend_pair_index i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem CompatibleValuationFamily.box (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w') : S.CompatibleValuationFamily (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := SmallRangeSequence.exists_common_small_range_bound hy.1 hy'.1
  refine ⟨_, (SubmoduleLimitModel.box hy hy').1, square_corner_bounds_of_eventual_dist_le ((constant_little_o_prime_scale 1).add (e.add e')) ?_⟩
  exact (exists_bounded_integral_approximation hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (dist_translate_scaled_sum _ _ _ _))
theorem CompatibleValuationFamily.smul (h : S.CompatibleValuationFamily x w) (t : ℝ≥0) : S.CompatibleValuationFamily (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := SubmoduleLimitModel.smul hy t
  refine ⟨y', hy', square_corner_bounds_of_eventual_dist_le ((constant_little_o_prime_scale 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (DenseRationalPlaceSystem.dist_map_to_residue_field_le p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, DenseRationalPlaceSystem.map_to_residue_field_smul_2] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (MetricCone.dist_smul_smul t _ _).le)
theorem CompatibleValuationFamily.aeval_preserves_congruence (h : S.CompatibleValuationFamily x w) (g : ProjectiveVarieties_1) : S.CompatibleValuationFamily (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (SubmoduleLimitModel.aeval_preserves_congruence hy g).1, e.congr_left fun p => ?_⟩
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, DenseRationalPlaceSystem.residue_map_permute]
  exact (((S.A.res p.2).isometry_configuration_permutation (g p.1)).dist_eq _ _).symm
theorem ad_mul_vec_eq_zero_map : S.CompatibleValuationFamily 0 fun _ => 0 :=
  (compatible_residues_of_limit (x := 0) zero_section_action).congr (square_corner_bounds_of_eventually_eq (.of_forall fun p =>
    gauge_eq_zero_iff.1 ((DenseRationalPlaceSystem.integrality_test_map_residue p.2 0).trans prime_local_map_zero)))

private theorem SubmoduleLimitModel.tendsto_prime_scale_bilinear_form {y y'} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1) : Tendsto (fun p =>
    MetricCone.matrix_family_bilinear_form (S.A.map_105 p.2 (y p.1)) (S.A.map_105 p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 (matrix_family_bilinear_form x z)) := by
  obtain ⟨ρ, hρ⟩ := SmallRangeSequence.exists_common_small_range_bound h.1 h'.1
  have low := (SubmoduleLimitModel.tendsto_bilinear_form_1 h h').comp R.tendsto_fst_ultrafilter
  have top := (tendsto_pow_atTop two_ne_zero).comp (prime_scale_tendsto_at_top (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (DenseRationalPlaceSystem.pairing_le_residue_pairing p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [exists_bounded_integral_approximation hρ, R.tendsto_fst_ultrafilter.eventually hρ, R.tendsto_fst_ultrafilter.eventually (RealScaleEstimates.eventually_one_le_scale R)]
    with p hp ⟨exists_map_of_commuting_action, h_loc_5030, hy, hy', _, range, _⟩ one
  have gp := (S.d.gradient_square_bound one_pos exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 hy) (scale_radius_one_iff.2 hy') p.2).2
  have small : ρ p.1 * S.A.homogeneous_gradient_estimate p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (DenseRationalPlaceSystem.scale_expression_nonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem SubmoduleLimitModel.normalized_metric_tendsto {y} (h : S.SubmoduleLimitModel y x.1) :
    Tendsto (fun p => MetricCone.isi_100 (S.A.map_105 p.2 (y p.1)) / S.lam p.1) R.prime_scale_filter (𝓝 (isi_100 x)) :=
  ((SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit h).1.comp R.tendsto_fst_ultrafilter).congr fun p => by rw [DenseRationalPlaceSystem.integrality_test_map_residue]; rfl
private theorem SubmoduleLimitModel.normalized_residue_distance_tendsto {y y'} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1) : Tendsto (fun p =>
    dist (S.A.map_105 p.2 (y p.1)) (S.A.map_105 p.2 (y' p.1)) / S.lam p.1) R.prime_scale_filter (𝓝 (dist x z)) := by
  have sq := (((h.normalized_metric_tendsto.pow 2).add (h'.normalized_metric_tendsto.pow 2)).sub
    ((h.tendsto_prime_scale_bilinear_form h').const_mul 2)).sqrt
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.frame_dist_sq_eq_integral, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), dist_sq_eq_symm_integral]
  congr 1
  ring

theorem CompatibleValuationFamily.tendsto_dist_lift (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.prime_scale_filter (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_div_prime_scale (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (SubmoduleLimitModel.normalized_residue_distance_tendsto hy hy')
theorem CompatibleValuationFamily.tendsto_scaled_values_of_submodule_limit (h : S.CompatibleValuationFamily x w) : Tendsto (fun p => MetricCone.isi_100 (w p) / S.lam p.1) R.prime_scale_filter (𝓝 (isi_100 x)) :=
  h.tendsto_dist_lift ad_mul_vec_eq_zero_map
theorem CompatibleValuationFamily.tendsto_bilinear_form_1 (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w') :
    Tendsto (fun p => MetricCone.matrix_family_bilinear_form (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 (matrix_family_bilinear_form x z)) := by
  rw [MetricConeWithPairing.independent_sum_matrix_estimate]
  refine ((((h.tendsto_scaled_values_of_submodule_limit.pow 2).add (h'.tendsto_scaled_values_of_submodule_limit.pow 2)).sub ((h.tendsto_dist_lift h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [MetricCone.matrix_family_bilinear_form]
  ring
theorem CompatibleValuationFamily.plane_interpolation_bound (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendsto_dist_lift h') (by simp))
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
