module

public import P.ExistsAlgClosedValuationExtension_M38286
public import P.ExistsThresholdForLogBound_M45441
public import P.AevalPreservesCongruence_M34102
public import P.ValuationBoundLinearCombination_M60125

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)
  {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraproductQuotient σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)

theorem logarithmic_expression_le (A : DenseRationalPlaceSystem) (_J : ℕ) : paired_integrals_eq_diagonal (A.M.Sub Unit) ≤ 1 := A.mass.le
def exists_multiple_of_eigenvalue_mem (lam : ℕ → ℕ) (y : ℕ → A.M.F) : Mri_100 𝔏 :=
  (𝔘.exists_computable_monotone_filtration_bound 1 (logarithmic_expression_le A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J

structure AuxiliarySizeBounds (σ : DivergentUltrafilterScale) (lam : ℕ → ℕ) : Prop where
  tendsto_div_zero_of_mul_lt_denominator : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J

variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
theorem AuxiliarySizeBounds.local_factor_congruence (hl : AuxiliarySizeBounds σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendsto_div_zero_of_mul_lt_denominator.eventually_ne_atTop 0

private theorem matrix_bound_of_scale_bounds (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) :
    matrix_family_bilinear_form (exists_multiple_of_eigenvalue_mem 𝔘 lam y) (exists_multiple_of_eigenvalue_mem 𝔘 lam z) = exists_pointwise_ultrafilter_limit σ.𝒰 (fun J => matrix_family_bilinear_form ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.exists_computable_monotone_filtration_bound 1 (logarithmic_expression_le A)).choose (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z ∧
      ∀ a, (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.exists_computable_monotone_filtration_bound 1 (logarithmic_expression_le A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [Mri_100.BoundedFiltration.truncate_normalized_eq (hy.exists_computable_growth_exponent J), Mri_100.BoundedFiltration.truncate_normalized_eq (hz.exists_computable_growth_exponent J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩

theorem projection_step_eq (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (β : ℝ) :
    (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrix_bound_of_scale_bounds 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.cls_eq_of_eventually_eq (hl.local_factor_congruence.mono fun J blo_104 => Mri_100.inv_nat_smul_step blo_104 _ _)
theorem step_le_initial_term (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) {b β : ℝ} (h : b < β) :
    (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (projection_step_eq 𝔘 hl hy β).le.trans (iInf₂_le b h)
theorem ultraproduct_step_le (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β := by
  rw [projection_step_eq 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
theorem bounded_filtration_of_ultralimit (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) : (exists_multiple_of_eigenvalue_mem 𝔘 lam y).BoundedFiltration c where
  low a ha := by
    refine top_le_iff.1 (𝔘.class_top.ge.trans (le_trans (𝔘.cls_eq_of_eventually_eq ?_).le (ultraproduct_step_le 𝔘 hl hy a)))
    filter_upwards [hl.local_factor_congruence] with J blo_104
    rw [← Mri_100.inv_nat_smul_step blo_104, (hy.exists_computable_growth_exponent J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((step_le_initial_term 𝔘 hl hy h₂).trans ((𝔘.cls_eq_of_eventually_eq ?_).trans 𝔘.closure_bot).le)
    filter_upwards [hl.local_factor_congruence] with J blo_104
    rw [← Mri_100.inv_nat_smul_step blo_104, (hy.exists_computable_growth_exponent J).high b h₁, Pi.bot_apply]
theorem tendsto_normalized_bilinear_form (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) :
    Tendsto (fun J => matrix_family_bilinear_form (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (matrix_family_bilinear_form (exists_multiple_of_eigenvalue_mem 𝔘 lam y) (exists_multiple_of_eigenvalue_mem 𝔘 lam z))) := by
  have bound : ∀ J, |matrix_family_bilinear_form ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (abs_bilinear_form_le_1 _ _).trans (mul_le_mul ((hy.exists_computable_growth_exponent J).exists_uniform_weight_power_bound c.cast_nonneg (logarithmic_expression_le A J))
      ((hz.exists_computable_growth_exponent J).exists_uniform_weight_power_bound c.cast_nonneg (logarithmic_expression_le A J)) (matrix_norm_nonneg _) c.cast_nonneg)
  rw [(matrix_bound_of_scale_bounds 𝔘 hy hz).1]
  refine (tendsto_ultrafilter_of_bounded_1 σ.𝒰 (.of_forall bound)).congr' (hl.local_factor_congruence.mono fun J _ => ?_)
  simp only [bilinear_form_smul_invariant, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem eigenvalue_constant_eq_one (hl : AuxiliarySizeBounds σ lam) : (exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => (Mri_100.const (lam J) : A.M.F)) = Mri_100.const 1 := by
  have hy := is_scale_bounded_sequence.const A lam
  ext β
  rcases le_or_gt β 1 with h | h
  · rw [Mri_100.const_step_eq_top h]
    refine top_le_iff.1 (𝔘.class_top.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (ultraproduct_step_le 𝔘 hl hy β)))
    exact Mri_100.const_step_eq_top (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [Mri_100.const_step_eq_bot_of_lt h, (bounded_filtration_of_ultralimit 𝔘 hl hy).high β (by simpa using h)]
theorem tendsto_normalized_action (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) :
    Tendsto (fun J => (y J).mul_volume_ball_le_lintegral_of_circle_average / lam J) σ.𝒰 (𝓝 (exists_multiple_of_eigenvalue_mem 𝔘 lam y).mul_volume_ball_le_lintegral_of_circle_average) := by
  have lim := tendsto_normalized_bilinear_form 𝔘 hl ((is_scale_bounded_sequence.const A lam).hei_100 (Nat.le_add_left 1 c)) (hy.hei_100 (Nat.le_add_right c 1))
  rw [eigenvalue_constant_eq_one 𝔘 hl, Mri_100.bilinear_form_const_left, one_mul] at lim
  refine lim.congr' (hl.local_factor_congruence.mono fun J blo_104 => ?_)
  simp only [Mri_100.bilinear_form_const_left]
  field_simp
theorem scaled_limit_add (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) :
    exists_multiple_of_eigenvalue_mem 𝔘 lam (fun J => y J ⊞₂ z J) = exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z := by
  have _ := hl
  rw [← (matrix_bound_of_scale_bounds 𝔘 hy hz).2.1, exists_multiple_of_eigenvalue_mem]
  simp only [smul_metric_cone_box]
theorem tendsto_scaled_dist_smul (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam y) (exists_multiple_of_eigenvalue_mem 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CompleteValuedLattice L] (a b : Mri_100 L), dist (ξ • a) b ^ 2 = ξ ^ 2 * matrix_family_bilinear_form a a + matrix_family_bilinear_form b b - 2 * ξ * matrix_family_bilinear_form a b :=
    fun a b => by rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, pairing_self_eq_norm_sq, pairing_self_eq_norm_sq]; ring
  have lim := ((((tendsto_normalized_bilinear_form 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendsto_normalized_bilinear_form 𝔘 hl hz hz)).sub
    ((tendsto_normalized_bilinear_form 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
theorem eigenvalue_multiple_action (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (g : ℕ → configuration_permutation_subgroup prime_measure_index) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)).step β = γ₀ ((exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, exists_eval_growth_lipschitz⟩ := 𝔘.exists_hom_of_period_map 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [Fin_101.val_eq_ratio_multiplier, A.ratio_multiplier_eq, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [projection_step_eq 𝔘 hl hy, projection_step_eq 𝔘 hl (hy.aeval_preserves_congruence g), iInf_subtype', iInf_subtype',
    CompleteValuedLattice.map_directed_infimum γ.mono exists_eval_growth_lipschitz anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm

theorem scale_bounded_sequence_of_estimate {r : ℕ → ℕ} (hy : ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r J) ∧ r J ≤ c * lam J) :
    A.is_scale_bounded_sequence lam c y := fun J => ⟨(hy J).1, (hy J).2.1.hei_100 (hy J).2.2⟩
theorem tendsto_scaled_log_weight (hl : AuxiliarySizeBounds σ lam) (hz : A.is_scale_bounded_sequence lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z).mul_volume_ball_le_lintegral_of_circle_average) := by
  rw [Mri_100.residue_weight_eq_succ]
  refine (hx.mul (tendsto_normalized_action 𝔘 hl hz)).congr' (hl.local_factor_congruence.mono fun J blo_104 => ?_)
  field_simp

theorem exists_scaled_log_approximation (hl : AuxiliarySizeBounds σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.type_a_weight_parity_condition (z J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubspaceSequence A σ, l.is_admissible_subspace_sequence ∧ R.U l = ((exists_alg_closed_valuation_extension R 𝔘).filtration_point (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.GeneratedSublattice U →
        d.finite_support_mul_log_norm (l.S J) (l.t J) U = d.finite_support_mul_log_norm (odd_block_subobject (z J) (r J)) (rational_row_matrix (x J) (r J)) U := by
  have T : ScaledIntegralFiltration σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.is_scale_bounded_sequence lam c z := scale_bounded_sequence_of_estimate fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.extend_assignment, T.extend_assignment_admissible, ?_, fun _ _ _ => rfl⟩
  have mem := (T.extend_assignment_admissible.U R).1
  have subobject_order_hom := fun S => ((exists_alg_closed_valuation_extension R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.exists_uniform_valuation_bound_of_is_algebraic (-(ξ * b')) ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds ((exists_multiple_of_eigenvalue_mem 𝔘 lam z).step b)) ≤ R.U T.extend_assignment := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((Closed_1.transform_le_transform_iff _ (subobject_order_hom _) (subobject_order_hom _)).2 ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds.mono (step_le_initial_term 𝔘 hl hs hb))).trans ?_
    rw [valuation_extension_class_eq R 𝔘 _ word]
    exact (R.map_shift _ _).ge.trans (R.mono (T.directional_difference_le_extension b' word fun _ => le_rfl))
  have le : ((exists_alg_closed_valuation_extension R 𝔘).filtration_point (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z)).pt.1 ≤ R.U T.extend_assignment := by
    refine (exists_alg_closed_valuation_extension R 𝔘).filtration_point_le ((bounded_filtration_of_ultralimit 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [MetricCone.nnreal_zero_smul, Mri_100.zero_step]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(bounded_filtration_of_ultralimit 𝔘 hl hs).low _ le_rfl] at this
        exact (Closed_1.span_power_bound_antitone_1 (by simpa using hβ) (subobject_order_hom _)).trans this
      · rw [Place_1.local_image_bot, Closed_1.transform_bot_1]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine Closed_1.le_of_forall_neg_epsilon mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [Mri_100.smul_step_bounds hξ, show -β = -ε + -(β - ε) by ring, Closed_1.matrix_pow_prod_add_single _ _ (subobject_order_hom _)]
      exact (Closed_1.transform_le_transform_iff _ (R.C.iterate_mem_ratio_closure _ _ (subobject_order_hom _)) (R.mem _)).2 this
  refine (Closed_1.eq_of_reverse_measure_le ((exists_alg_closed_valuation_extension R 𝔘).filtration_point _).pt.2 mem le ?_).symm
  exact (T.valuation_bound_linear_combination R (tendsto_scaled_log_weight 𝔘 hl hs hx)).trans ((exists_alg_closed_valuation_extension R 𝔘).filtration_point_value _).ge
theorem relative_weight_comparison {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.GeneratedSublattice (U J)) :
    Tendsto (fun J => d.finite_support_mul_log_norm (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.relative_subobject_weight (R.U (fg_adjoin_and_is_transcendence_basis U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, compact_chart_density_gluing⟩ := h.U R
  obtain ⟨pure, rk⟩ := adjoin_rank_comparison R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed_1.principal_part_density_bound pure mem φ).2
  rw [← Closed_1.relative_weight_of_level_bound pure mem (Closed_1.Bounded_1.mono hφ₀ h₁).2, Closed_1.pow_unit_1, mul_comm] at value
  have lim := (compact_chart_density_gluing.sub (joined_weight_bound R h hU φ)).add (rk.mul (σ.tendsto_log_approx_div_scale φ))
  have err := (((DivergentUltrafilterScale.is_admissible_scale_sequence.expansion_const_mul l.rank 2).add σ.admissible_scale_one).tendsto_scaled_reciprocal_bound_zero).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_map_eq_top, σ.eventually_scale_pos] with J blo_104 top hu
  have norm : rational_matrix_height_bound (l.t J) (rational_approximation (σ.u J) φ) := fun k i => (blo_104 k i).trans <| by
    rw [rational_approximation, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have h_loc_7279 := d.abs_log_norm_sub_le (l.word J) top (hU J) (rational_approximation_pos_1 (σ.u J) φ) norm
  rw [Fintype.card_fin] at h_loc_7279
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr

section Sum
variable {v : Place_1 𝔏} {n : v.T.toCommensurableSublatticeFamily.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.GeneratedSublattice (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (𝔘.cls U)) n.pt.1)))
include lim

theorem filtration_step_difference_bound (hy : ∀ J, A.type_a_weight_parity_condition (y J)) (hb : v.T.Bounded_1 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have supported_relation_weight : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, reduction_of_canonical_height_hypotheses⟩ := h 0 0 le_rfl
    exact reduction_of_canonical_height_hypotheses.not_ge (h a b hab).1
  choose a b hab supported_relation_weight using supported_relation_weight
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendsto_val_of_error_tendsto_zero fun J => (y J).step (a J)).sub
    (𝔘.tendsto_val_of_error_tendsto_zero fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.relative_weight_difference_le hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J blo_104 => supported_relation_weight J blo_104.le

theorem tendsto_integral_rescaled_step (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hφ : 0 ≤ φ) (hb : v.T.Bounded_1 n.pt.1 φ)
    (h0 : v.compact_chart_density_gluing n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n ProjectiveKobayashiChain.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have h_loc_3920 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, h_arg_6206⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [h_arg_6206, mul_one]; exact hK') h_loc_3920
  rw [← h_arg_6206, mul_assoc, mul_div_cancel_left₀ _ h_loc_3920.ne'] at small
  have mab_100 := v.discretized_filtration_comparison (bounded_filtration_of_ultralimit 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => step_le_initial_term 𝔘 hl hy (by push_cast; linarith)) (fun i => ultraproduct_step_le 𝔘 hl hy _) (K := K) (by linarith)
  have sums_1 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sums_1 (ε / 3) (by positivity), hl.local_factor_congruence,
    filtration_step_difference_bound 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne exists_eval_growth_lipschitz
  have h₂ := (hy.exists_computable_growth_exponent J).step_integral_approximation ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) exists_eval_growth_lipschitz (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← h_arg_6206]; field_simp
  have m : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  simp only [Mri_100.inv_nat_smul_step ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ mab_100
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, mab_100.1, mab_100.2]
end Sum

theorem weighted_step_average (hl : AuxiliarySizeBounds σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), Fin_101.eta_100 ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.local_factor_congruence] with J blo_104
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), Fin_101.eta_100 ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CompleteValuedLattice.val_le_total _).trans (logarithmic_expression_le A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => Fin_101.subspace_measure_nonneg_1 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)

theorem ultralimit_subspace_identity (hl : AuxiliarySizeBounds σ lam) {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) {r : ℕ → ℕ}
    (hy : ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.exists_uniform_valuation_bound_of_is_algebraic (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.finite_support_mul_log_norm (l.S J) (l.t J) ((y J).step i) -
      Fin_101.eta_100 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, compact_chart_density_gluing⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.finite_support_mul_log_norm (l.S J) (l.t J) U - Fin_101.eta_100 U * d.rational_matrix_weight_1 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.log_norm_bot_eq_zero (l.word J), Fin_101.bottom_weight_eq_zero]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.finite_degree_top, show Fin_101.eta_100 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.GeneratedSublattice (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.relative_subobject_weight ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := adjoin_rank_comparison R U hU
    rw [valuation_extension_class_eq R 𝔘 U hU, hn, ← neg_neg (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing _), Closed_1.relative_weight_shift pure mem, neg_mul, mul_comm]
    exact ((relative_weight_comparison R h U hU).sub (rk.mul compact_chart_density_gluing)).congr fun J => by simp only [χ]; ring
  have hb : R.C.Bounded_1 n.pt.1 (|φ| + |R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)|) :=
    hn ▸ (Closed_1.Bounded_1.mono hφ (le_abs_self φ)).exists_uniform_valuation_bound_of_is_algebraic (R.mem l) _
  have h0 : (exists_alg_closed_valuation_extension R 𝔘).compact_chart_density_gluing n = 0 := by
    change R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0
    rw [hn, Closed_1.chart_density_shift _ mem]
    simp
  have main := tendsto_integral_rescaled_step 𝔘 (v := exists_alg_closed_valuation_extension R 𝔘) lim hl (scale_bounded_sequence_of_estimate hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.rational_matrix_weight_1 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using compact_chart_density_gluing.sub ha
  have sum := main.add (weighted_step_average (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.local_factor_congruence.mono fun J blo_104 => ?_)
  simp only [Mri_100.inv_nat_smul_step blo_104]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.integral_step_eq_sum_1 _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)

theorem subobject_weight_estimate (hl : AuxiliarySizeBounds σ lam) {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) {r : ℕ → ℕ}
    (hy : ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.exists_uniform_valuation_bound_of_is_algebraic (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.finite_support_mul_log_norm (l.S J) (l.t J) ((y J).step i) -
      Fin_101.eta_100 ((y J).step i) * (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n)) :=
  ultralimit_subspace_identity R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.eventually_scale_pos.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm

end SubspaceSequence
end Ari_102
