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

private theorem constant_little_o_prime_scale (c : ℝ) : (fun _ => c) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((RealScaleEstimates.tendsto_lambda_at_top_1 S).comp R.tendsto_fst_ultrafilter)))
private theorem square_corner_bounds_of_eventual_dist_le {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.prime_scale_filter, dist (w p) (w' p) ≤ e p) : S.SquareCornerBounds w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem tendsto_div_prime_scale {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.prime_scale_filter (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.prime_scale_filter (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem SquareCornerBounds.symm (h : S.SquareCornerBounds w w') : S.SquareCornerBounds w' w := by
  unfold SquareCornerBounds at *
  simpa only [dist_comm] using h
theorem SquareCornerBounds.trans (h : S.SquareCornerBounds w w') (h' : S.SquareCornerBounds w' w'') : S.SquareCornerBounds w w'' := by
  exact square_corner_bounds_of_eventual_dist_le (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem square_corner_bounds_of_eventually_eq (h : ∀ᶠ p in R.prime_scale_filter, w p = w' p) : S.SquareCornerBounds w w' := by
  exact square_corner_bounds_of_eventual_dist_le (constant_little_o_prime_scale 0) (h.mono fun p hp => by simp [hp])
theorem compatible_residues_of_limit {y} (h : S.SubmoduleLimitModel y x.1) : S.CompatibleValuationFamily x fun p => S.A.map_105 p.2 (y p.1) := by
  exact ⟨y, h, (constant_little_o_prime_scale 0).congr_left fun p => (dist_self _).symm⟩
theorem CompatibleValuationFamily.mab_100 (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily x w') : S.SquareCornerBounds w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using SubmoduleLimitModel.tendsto_dist_lift hy h₀
  refine SquareCornerBounds.trans (SquareCornerBounds.symm (w := fun p => S.A.map_105 p.2 (y p.1)) hn) (SquareCornerBounds.trans (square_corner_bounds_of_eventual_dist_le
    ((RealScaleEstimates.little_o_of_div_tendsto_zero S lim).comp_tendsto R.tendsto_fst_ultrafilter) (.of_forall fun p => ?_)) hn')
  simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem CompatibleValuationFamily.congr (h : S.CompatibleValuationFamily x w) (e : S.SquareCornerBounds w w') : S.CompatibleValuationFamily x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, SquareCornerBounds.trans (w := fun p => S.A.map_105 p.2 (y p.1)) hn e⟩
theorem exists_bounded_integral_approximation {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ S.A.type_a_weight_parity_condition (y' i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧
      weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.prime_scale_filter, S.A.homogeneous_gradient_estimate p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.map_105 p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.map_105 p.2 (y p.1) ⊞₂ S.A.map_105 p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have h_loc_3134 := (UltrafilterScale.index_tendsto_at_top (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.eventually_le_inv_scale_sq _ (.of_forall fun i P => DenseRationalPlaceSystem.scale_expression_nonneg P (y i) (y' i))
    ((h.and h_loc_3134).mono fun i ⟨⟨exists_map_of_commuting_action, h_loc_5030, hy, hy', h1, hρ, hD, hD'⟩, blo_104⟩ s => ?_)).and
    (R.tendsto_fst_ultrafilter.eventually (h.and h_loc_3134))).mono
      fun p ⟨hp, ⟨exists_map_of_commuting_action, h_loc_5030, hy, hy', _, hρ, _⟩, blo_104⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 hy)
      (scale_radius_one_iff.2 hy')
    have := (S.d.summable_log_prime_weights one_pos exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 hy)
      (scale_radius_one_iff.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [SubspaceDegree.profile_distance] at box
    beta_reduce
    simp only [mul_comm (S.A.homogeneous_gradient_estimate _ _ _)]
    linarith [S.d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box h_loc_5030), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right blo_104 h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.gradient_square_bound one_pos exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 hy)
      (scale_radius_one_iff.2 hy') p.2).1.trans ?_)
    have hcol := DenseRationalPlaceSystem.scale_expression_nonneg p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem eventually_le_scale_of_is_big_o {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have blo_104 := UltrafilterScale.index_tendsto_at_top (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp blo_104).eventually_ge_atTop C,
    blo_104.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem SmallRangeSequence.prime_parameter_growth_bound {y} (h : S.SmallRangeSequence y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, eventually_le_scale_of_is_big_o ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left (max C 1)),
    RealScaleEstimates.eventually_one_le_scale R] with i hi hl blo_104
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have h_loc_16021 : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg h_loc_16021] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 h_loc_16021,
    mul_nonneg (mul_nonneg h0 h0) h_loc_16021, sq_nonneg (R.J i)]
theorem CompatibleValuationFamily.box (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w') : S.CompatibleValuationFamily (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, scaled_pair_sum, hρ⟩ := hy.1.range
  obtain ⟨ρ', extend_pair_index, h_loc_17569⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, weighted_atlas_transform.is_bounded_integral_filtration u r → r ≤ r' → weighted_atlas_transform.is_bounded_integral_filtration u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (SubmoduleLimitModel.box hy hy').1, square_corner_bounds_of_eventual_dist_le ((constant_little_o_prime_scale 1).add (hn.add hn'))
    ((exists_bounded_integral_approximation (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (MetricCone.dist_translate_scaled_sum _ _ _ _)))⟩
  filter_upwards [eventually_le_scale_of_is_big_o ((hρ.add h_loc_17569).add (RealScaleEstimates.const_is_big_o_tenth_power R 1)),
    SmallRangeSequence.prime_parameter_growth_bound hy.1, SmallRangeSequence.prime_parameter_growth_bound hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (scaled_pair_sum i) (by omega), of_le (extend_pair_index i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem CompatibleValuationFamily.smul (h : S.CompatibleValuationFamily x w) (t : ℝ≥0) : S.CompatibleValuationFamily (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, mab_100, -⟩ := SubmoduleLimitModel.smul hy t
  exact ⟨y', hy', square_corner_bounds_of_eventual_dist_le ((constant_little_o_prime_scale 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.map_105 p.2 (t • y p.1)) _).trans (add_le_add
      (((DenseRationalPlaceSystem.dist_map_to_residue_field_le p.2).dist_le_mul _ _).trans (by simpa using mab_100 p.1))
      (le_of_eq (by rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]))))⟩
theorem CompatibleValuationFamily.aeval_preserves_congruence (h : S.CompatibleValuationFamily x w) (g : ProjectiveVarieties_1) : S.CompatibleValuationFamily (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (SubmoduleLimitModel.aeval_preserves_congruence hy g).1, hn.congr_left fun p => ?_⟩
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, DenseRationalPlaceSystem.residue_map_permute]
  exact (((S.A.res p.2).isometry_configuration_permutation (g p.1)).dist_eq _ _).symm
theorem ad_mul_vec_eq_zero_map : S.CompatibleValuationFamily 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.map_105 P 0 = 0 := fun P => Mri_100.order_transfer_zero _ _ _
  exact ⟨fun _ => 0, zero_section_action, (constant_little_o_prime_scale 0).congr_left fun p => by simp [h0]⟩
private theorem tendsto_normalized_residue_value {y} (h : S.SubmoduleLimitModel y x.1) :
    Tendsto (fun p => MetricCone.isi_100 (S.A.map_105 p.2 (y p.1)) / S.lam p.1) R.prime_scale_filter (𝓝 (isi_100 x)) :=
  ((SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit h).1.comp R.tendsto_fst_ultrafilter).congr fun p => by
    simp only [Function.comp_apply, DenseRationalPlaceSystem.integrality_test_map_residue]
private theorem SubmoduleLimitModel.normalized_residue_distance_tendsto {y y'} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1) :
    Tendsto (fun p =>
    dist (S.A.map_105 p.2 (y p.1)) (S.A.map_105 p.2 (y' p.1)) / S.lam p.1) R.prime_scale_filter (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := CompatibleValuationFamily.box (compatible_residues_of_limit h) (compatible_residues_of_limit h')
  have lim := ((((tendsto_normalized_residue_value h).pow 2).const_mul 2).add (((tendsto_normalized_residue_value h').pow 2).const_mul 2)).sub
    ((tendsto_div_prime_scale hn (fun p => by unfold MetricCone.isi_100; exact abs_dist_sub_le _ _ _) (tendsto_normalized_residue_value hw)
    (b := fun p => MetricCone.isi_100 (S.A.map_105 p.2 (y p.1) ⊞₂ S.A.map_105 p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * isi_100 x ^ 2 + 2 * isi_100 z ^ 2 - isi_100 (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, MetricConeWithPairing.frame_dist_sq_eq_integral]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, MetricCone.dist_sq_eq_symm_integral, MetricCone.norm_add_sq_1]
  ring_nf
theorem CompatibleValuationFamily.tendsto_dist_lift (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.prime_scale_filter (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine tendsto_div_prime_scale (hn.add hn') (fun p => ?_) (SubmoduleLimitModel.normalized_residue_distance_tendsto hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem CompatibleValuationFamily.tendsto_scaled_values_of_submodule_limit (h : S.CompatibleValuationFamily x w) :
    Tendsto (fun p => MetricCone.isi_100 (w p) / S.lam p.1) R.prime_scale_filter (𝓝 (isi_100 x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine tendsto_div_prime_scale hn (fun p => ?_) (tendsto_normalized_residue_value hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem CompatibleValuationFamily.tendsto_bilinear_form_1 (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w') :
    Tendsto (fun p => MetricCone.matrix_family_bilinear_form (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 (matrix_family_bilinear_form x z)) := by
  have lim := ((h.tendsto_scaled_values_of_submodule_limit.pow 2).add (h'.tendsto_scaled_values_of_submodule_limit.pow 2)).sub
    ((h.tendsto_dist_lift h').pow 2) |>.div_const 2
  rw [← MetricConeWithPairing.independent_sum_matrix_estimate] at lim
  refine lim.congr fun p => ?_
  simp only [MetricCone.matrix_family_bilinear_form, div_pow]
  ring
theorem CompatibleValuationFamily.plane_interpolation_bound (h : S.CompatibleValuationFamily x w) (h' : S.CompatibleValuationFamily z w) : x = z := by
  have lim := h.tendsto_dist_lift h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
