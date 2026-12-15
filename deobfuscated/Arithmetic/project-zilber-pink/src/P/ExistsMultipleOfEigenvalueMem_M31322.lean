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
theorem AuxiliarySizeBounds.local_factor_congruence (hl : AuxiliarySizeBounds σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 :=
  hl.tendsto_div_zero_of_mul_lt_denominator.eventually_ne_atTop 0
private theorem truncate_normalized_eq (hy : A.is_scale_bounded_sequence lam c y) (J : ℕ) :
    ((lam J : ℝ≥0)⁻¹ • y J).prime_weight_bound_of_uniform_estimate c = (lam J : ℝ≥0)⁻¹ • y J :=
  Mri_100.BoundedFiltration.truncate_normalized_eq (by rw [NNReal.coe_natCast]; exact hy.exists_computable_growth_exponent J)
private theorem matrix_bound_of_scale_bounds (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) :
    matrix_family_bilinear_form (exists_multiple_of_eigenvalue_mem 𝔘 lam y) (exists_multiple_of_eigenvalue_mem 𝔘 lam z) =
             exists_pointwise_ultrafilter_limit σ.𝒰 (fun J => matrix_family_bilinear_form ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.exists_computable_monotone_filtration_bound 1 (logarithmic_expression_le A)).choose
          (fun J => (lam J : ℝ≥0)⁻¹ • y J ⊞₂ (lam J : ℝ≥0)⁻¹ • z J) =
        exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z ∧
      ∀ a, (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step a =
        ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.exists_computable_monotone_filtration_bound 1 (logarithmic_expression_le A)).choose_spec _ _ fun ε hε =>
    ⟨c, .of_forall fun J => by simp [truncate_normalized_eq hy, truncate_normalized_eq hz, hε.le]⟩
private theorem small_range_measure_transfer (hy : A.is_scale_bounded_sequence lam c y) : Mri_100.ultrafilter_family_condition σ.𝒰 fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  .complete_filtration_of_local_constancy c (.of_forall (truncate_normalized_eq hy))
private theorem normalized_ultrafilter_element_eq (hy : A.is_scale_bounded_sequence lam c y) :
    exists_multiple_of_eigenvalue_mem 𝔘 lam y = 𝔘.uniform_bound_of_projective_generators fun J => (lam J : ℝ≥0)⁻¹ • y J :=
  Mri_100.ext (funext fun a => ((matrix_bound_of_scale_bounds 𝔘 hy hy).2.2 a).trans (𝔘.ultrafilter_step (small_range_measure_transfer hy) a).symm)
theorem projection_step_eq (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (β : ℝ) :
    (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrix_bound_of_scale_bounds 𝔘 hy hy).2.2]
  refine iInf_congr fun b => iInf_congr fun _ => 𝔘.cls_eq_of_eventually_eq ?_
  filter_upwards [hl.local_factor_congruence] with J blo_104 using Mri_100.inv_nat_smul_step blo_104 _ _
theorem step_le_initial_term (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) {b β : ℝ} (h : b < β) :
    (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [projection_step_eq 𝔘 hl hy]
  exact iInf₂_le b h
theorem ultraproduct_step_le (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β := by
  rw [projection_step_eq 𝔘 hl hy]
  exact le_iInf₂ fun b hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (Nat.cast_nonneg _))
theorem bounded_filtration_of_ultralimit (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) : (exists_multiple_of_eigenvalue_mem 𝔘 lam y).BoundedFiltration c := by
  have w := Mri_100.bounded_filtration_truncate (exists_multiple_of_eigenvalue_mem 𝔘 lam y) c
  rw [NNReal.coe_natCast, normalized_ultrafilter_element_eq 𝔘 hy, ← 𝔘.projective_weight_bound_eq (small_range_measure_transfer hy)] at w
  rw [normalized_ultrafilter_element_eq 𝔘 hy]
  simpa only [truncate_normalized_eq hy] using w
theorem tendsto_normalized_bilinear_form (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) :
    Tendsto (fun J => matrix_family_bilinear_form (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰
      (𝓝 (matrix_family_bilinear_form (exists_multiple_of_eigenvalue_mem 𝔘 lam y) (exists_multiple_of_eigenvalue_mem 𝔘 lam z))) := by
  rw [normalized_ultrafilter_element_eq 𝔘 hy, normalized_ultrafilter_element_eq 𝔘 hz]
  refine (𝔘.tendsto_bilinear_form_1 (small_range_measure_transfer hy) (small_range_measure_transfer hz)).congr fun J => ?_
  rw [MetricCone.bilinear_form_smul_left, MetricCone.matrix_family_pairing_comm, MetricCone.bilinear_form_smul_left, MetricCone.matrix_family_pairing_comm (z J)]
  push_cast
  ring
theorem tendsto_normalized_action (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) :
    Tendsto (fun J => (y J).mul_volume_ball_le_lintegral_of_circle_average / lam J) σ.𝒰 (𝓝 (exists_multiple_of_eigenvalue_mem 𝔘 lam y).mul_volume_ball_le_lintegral_of_circle_average) := by
  rw [normalized_ultrafilter_element_eq 𝔘 hy]
  refine (𝔘.tendsto_projective_generators (small_range_measure_transfer hy)).congr fun J => ?_
  rw [Mri_100.residue_weight_eq_succ]
  push_cast
  ring
theorem scaled_limit_add (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) :
    exists_multiple_of_eigenvalue_mem 𝔘 lam (fun J => y J ⊞₂ z J) = exists_multiple_of_eigenvalue_mem 𝔘 lam y ⊞₂ exists_multiple_of_eigenvalue_mem 𝔘 lam z := by
  rw [← (matrix_bound_of_scale_bounds 𝔘 hy hz).2.1]
  exact congrArg (𝔘.exists_computable_monotone_filtration_bound 1 (logarithmic_expression_le A)).choose (funext fun J => MetricCone.smul_metric_cone_box _ _ _)
theorem tendsto_scaled_dist_smul (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰
      (𝓝 (dist (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam y) (exists_multiple_of_eigenvalue_mem 𝔘 lam z))) := by
  have hξ := 𝔘.projective_generator_scaling (small_range_measure_transfer hy) (t := fun _ => ξ) tendsto_const_nhds
  rw [normalized_ultrafilter_element_eq 𝔘 hy, normalized_ultrafilter_element_eq 𝔘 hz, ← hξ.2]
  refine (𝔘.tendsto_dist_lift hξ.1 (small_range_measure_transfer hz)).congr fun J => ?_
  rw [smul_smul, mul_comm, ← smul_smul, MetricCone.dist_smul_smul]
  push_cast
  ring
theorem eigenvalue_multiple_action (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (g : ℕ → configuration_permutation_subgroup prime_measure_index) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)).step β = γ₀ ((exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β) := by
  have eta_100 : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S) = val S :=
    fun J => A.ratio_multiplier_eq (g J) Unit
  obtain ⟨F, hF, -⟩ := 𝔘.exists_hom_of_period_map 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [eta_100, eta_100, one_mul]⟩)
  have wed_100 : ∀ S, val (F S) = val S := fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.matrix_parameter_pos, eta_100]
  have ht : F ⊤ = ⊤ := by
    rw [← 𝔘.class_top, hF]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).app_top)
  have e := 𝔘.ultraproduct_valuation_compatibility 𝔘 (fun J => ⟨(A.act.hom (g J)).app Unit, OrderHomClass.mono _⟩)
    (fun J => A.ratio_multiplier_eq (g J) Unit) (fun J => (A.act.hom (g J)).app_top) F wed_100 ht hF (small_range_measure_transfer hy)
  simp only [Mri_100.filtration_map_smul_1] at e
  obtain ⟨S, hS⟩ := 𝔘.surj ((exists_multiple_of_eigenvalue_mem 𝔘 lam y).step β)
  rw [normalized_ultrafilter_element_eq 𝔘 (hy.aeval_preserves_congruence g), ← hS, h, ← hF, hS, normalized_ultrafilter_element_eq 𝔘 hy, ← Mri_100.map_filtration_step F wed_100 ht, e]
  rfl
theorem scale_bounded_sequence_of_estimate {r : ℕ → ℕ}
    (hy : ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r J) ∧ r J ≤ c * lam J) : A.is_scale_bounded_sequence lam c y :=
  fun J => ⟨(hy J).1, (hy J).2.1.hei_100 (hy J).2.2⟩
theorem tendsto_scaled_log_weight (hl : AuxiliarySizeBounds σ lam) (hz : A.is_scale_bounded_sequence lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰
      (𝓝 (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z).mul_volume_ball_le_lintegral_of_circle_average) := by
  rw [Mri_100.residue_weight_eq_succ, mul_comm (ξ : ℝ)]
  refine ((tendsto_normalized_action 𝔘 hl hz).mul hx).congr' ?_
  filter_upwards [hl.local_factor_congruence] with J blo_104
  rw [div_mul_div_comm, mul_left_comm, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 blo_104)]
theorem exists_scaled_log_approximation (hl : AuxiliarySizeBounds σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.type_a_weight_parity_condition (z J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : SubspaceSequence A σ, l.is_admissible_subspace_sequence ∧ R.U l = ((exists_alg_closed_valuation_extension R 𝔘).filtration_point (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.GeneratedSublattice U →
        d.finite_support_mul_log_norm (l.S J) (l.t J) U = d.finite_support_mul_log_norm (odd_block_subobject (z J) (r J)) (rational_row_matrix (x J) (r J)) U := by
  have h : ScaledIntegralFiltration σ lam c z r x ξ := ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1,
    fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hy : A.is_scale_bounded_sequence lam c z := scale_bounded_sequence_of_estimate fun J => ⟨(hz J).1, (hz J).2.1, (hz J).2.2.1⟩
  have hU := (h.extend_assignment_admissible.U R).1
  refine ⟨h.extend_assignment, h.extend_assignment_admissible, (Closed_1.eq_of_reverse_measure_le ((exists_alg_closed_valuation_extension R 𝔘).filtration_point _).pt.2 hU ?_
    ((h.valuation_bound_linear_combination R (tendsto_scaled_log_weight 𝔘 hl hy hx)).trans ((exists_alg_closed_valuation_extension R 𝔘).filtration_point_value _).ge)).symm,
    fun _ _ _ => rfl⟩
  refine (exists_alg_closed_valuation_extension R 𝔘).filtration_point_le ((bounded_filtration_of_ultralimit 𝔘 hl hy).smul ξ) hU fun β =>
    Closed_1.le_of_forall_neg_epsilon hU fun ε hε => ?_
  by_cases hbot : ξ = 0 ∧ 0 < β
  · obtain ⟨rfl, h0⟩ := hbot
    rw [MetricCone.nnreal_zero_smul, Mri_100.zero_step, if_neg (not_le.2 h0), Place_1.local_image_bot, Closed_1.transform_bot_1]
    exact bot_le
  obtain ⟨b₀, b, hb, hβ, hs⟩ : ∃ b₀ b : ℝ, b < b₀ ∧ β ≤ ε + ξ * b ∧
      (ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z).step β ≤ (exists_multiple_of_eigenvalue_mem 𝔘 lam z).step b₀ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine ⟨-c, -c - 1, by linarith, ?_,
        le_top.trans_eq ((bounded_filtration_of_ultralimit 𝔘 hl hy).low _ le_rfl).symm⟩
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith [not_lt.1 fun h => hbot ⟨rfl, h⟩]
    · have hp : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine ⟨β / ξ, (β - ε) / ξ, (div_lt_div_iff_of_pos_right hp).2 (by linarith), ?_,
        (Mri_100.smul_step_bounds hξ _ _).le⟩
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
  have w : ∀ J, A.GeneratedSublattice ((z J).step (b * lam J)) := fun J => (hz J).1.2 _
  have hY := (adjoin_rank_comparison R _ w).1.1
  calc R.C.exists_uniform_valuation_bound_of_is_algebraic (-β) ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds ((ξ • exists_multiple_of_eigenvalue_mem 𝔘 lam z).step β))
    _ ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U (fg_adjoin_and_is_transcendence_basis _ w)) := (Closed_1.transform_le_transform_iff _ ((exists_alg_closed_valuation_extension R 𝔘).pure _).1 hY).2
        (((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds.mono (hs.trans (step_le_initial_term 𝔘 hl hy hb))).trans (valuation_extension_class_eq R 𝔘 _ w).le)
    _ ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-ε + -(ξ * b)) (R.U (fg_adjoin_and_is_transcendence_basis _ w)) := Closed_1.span_power_bound_antitone_1 (by linarith) hY
    _ = R.C.exists_uniform_valuation_bound_of_is_algebraic (-ε) (R.U (valuation_of_directional_difference (ξ * b) (fg_adjoin_and_is_transcendence_basis _ w))) := by
      rw [Closed_1.matrix_pow_prod_add_single _ _ hY]; exact congrArg _ (R.map_shift _ _).symm
    _ ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-ε) (R.U h.extend_assignment) :=
      (Closed_1.transform_le_transform_iff _ (R.mem _) (R.C.matrix_card_le _ hU)).2 (R.mono (h.directional_difference_le_extension b w fun _ => le_rfl))
theorem relative_weight_comparison {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (U : ℕ → A.M.Sub Unit)
    (hU : ∀ J, A.GeneratedSublattice (U J)) :
    Tendsto (fun J => d.finite_support_mul_log_norm (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰
      (𝓝 (R.C.relative_subobject_weight (R.U (fg_adjoin_and_is_transcendence_basis U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, compact_chart_density_gluing⟩ := h.U R
  obtain ⟨pure, rk⟩ := adjoin_rank_comparison R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ :=
    ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (Closed_1.principal_part_density_bound pure mem φ).2
  rw [← Closed_1.relative_weight_of_level_bound pure mem (Closed_1.Bounded_1.mono hφ₀ h₁).2, Closed_1.pow_unit_1] at value
  have err := ((DivergentUltrafilterScale.is_admissible_scale_sequence.expansion_const_mul l.rank 2).add σ.admissible_scale_one).tendsto_scaled_reciprocal_bound_zero.const_mul 3
  rw [mul_zero] at err
  rw [value, mul_comm φ]
  refine ((compact_chart_density_gluing.sub (joined_weight_bound R h hU φ)).add (rk.mul (σ.tendsto_log_approx_div_scale φ))).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.eventually_map_eq_top, σ.eventually_scale_pos] with J blo_104 top hu
  have norm : rational_matrix_height_bound (l.t J) (rational_approximation (σ.u J) φ) := fun k i => (blo_104 k i).trans <| by
    rw [rational_approximation, if_pos h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have app := d.abs_log_norm_sub_le (l.word J) top (hU J) (rational_approximation_pos_1 (σ.u J) φ) norm
  rw [Fintype.card_fin] at app
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div,
    abs_of_pos hu, abs_sub_comm]
  exact div_le_div_of_nonneg_right app hu.le
section Sum
variable {v : Place_1 𝔏} {n : v.T.toCommensurableSublatticeFamily.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.GeneratedSublattice (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (𝔘.cls U)) n.pt.1)))
include lim

theorem filtration_step_difference_bound (hy : ∀ J, A.type_a_weight_parity_condition (y J)) (hb : v.T.Bounded_1 n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  let E J a b := |χ J ((y J).step a) - χ J ((y J).step b)| ≤
    φ * (val ((y J).step a) - val ((y J).step b)) + ε
  have pick : ∀ J, ∃ a b, a ≤ b ∧ (E J a b → ∀ a b, a ≤ b → E J a b) := fun J => by
    by_contra! h
    obtain ⟨a, b, hab, reduction_of_canonical_height_hypotheses⟩ := (h 0 0 le_rfl).2
    exact reduction_of_canonical_height_hypotheses (h a b hab).1
  choose a b hab hp using pick
  have lhs := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have rhs := (((𝔘.tendsto_val_of_error_tendsto_zero fun J => (y J).step (a J)).sub
    (𝔘.tendsto_val_of_error_tendsto_zero fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.relative_weight_difference_le hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [lhs.eventually_lt rhs lt] with J blo_104 using hp J blo_104.le
theorem tendsto_integral_rescaled_step (hl : AuxiliarySizeBounds σ lam) (hy : A.is_scale_bounded_sequence lam c y) (hφ : 0 ≤ φ)
    (hb : v.T.Bounded_1 n.pt.1 φ) (h0 : v.compact_chart_density_gluing n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰
      (𝓝 (v.b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h_le_2837⟩ := exists_pos_mul_lt (div_pos hε three_pos) (2 * dist n ProjectiveKobayashiChain.o + 2 * φ)
  obtain ⟨K, hK⟩ := exists_nat_ge ((c + δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  have h_le_6700 : (0 : ℝ) < δ * (2 * K) := by linarith [c.cast_nonneg (α := ℝ)]
  obtain ⟨η, hη, e⟩ : ∃ η : ℝ, 0 < η ∧ δ * (2 * K) * η = ε / 3 :=
    ⟨ε / 3 / (δ * (2 * K)), by positivity, mul_div_cancel₀ _ h_le_6700.ne'⟩
  have mab_100 := v.discretized_filtration_comparison (bounded_filtration_of_ultralimit 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => step_le_initial_term 𝔘 hl hy (by push_cast; linarith)) (fun i => ultraproduct_step_le 𝔘 hl hy _) hK
  have sums_1 := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  filter_upwards [Metric.tendsto_nhds.1 sums_1 (ε / 3) (by positivity), hl.local_factor_congruence,
    filtration_step_difference_bound 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne exists_eval_growth_lipschitz
  have h₂ := (hy.exists_computable_growth_exponent J).step_integral_approximation ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J)
    exists_eval_growth_lipschitz (K := K) (by linarith)
  simp only [Mri_100.inv_nat_smul_step ne _ (_ * δ), show paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.mass, mul_one,
    mul_add δ] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ mab_100
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, mab_100.1, mab_100.2, e]
end Sum

theorem weighted_step_average (hl : AuxiliarySizeBounds σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), Fin_101.eta_100 ((y J).step i) * a J) / (lam J * σ.u J))
      σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.local_factor_congruence, σ.eventually_scale_pos] with J blo_104 hu
  have hp : (0 : ℝ) < lam J * σ.u J := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero blo_104)) hu
  have hs := Finset.sum_le_card_nsmul (Finset.Ioc (-(r J : ℤ)) (r J))
    (fun i => Fin_101.eta_100 ((y J).step i)) 1 fun i _ =>
      (CompleteValuedLattice.val_le_total ((y J).step i)).trans_eq A.mass
  rw [Int.card_Ioc, show ((r J : ℤ) - -(r J : ℤ)).toNat = 2 * r J by omega, nsmul_eq_mul,
    mul_one] at hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← Finset.sum_mul, abs_mul, div_le_iff₀ hp, abs_div,
    abs_of_pos hu, abs_of_nonneg (Finset.sum_nonneg fun (i : ℤ) _ =>
      show (0 : ℝ) ≤ Fin_101.eta_100 ((y J).step i) from CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one ((y J).step i))]
  have hr' : (r J : ℝ) ≤ c * lam J := by exact_mod_cast hr J
  calc _ ≤ 2 * c * lam J * |a J| := by gcongr; push_cast at hs; linarith
    _ = _ := by field_simp
theorem ultralimit_subspace_identity (hl : AuxiliarySizeBounds σ lam) {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) {r : ℕ → ℕ}
    (hy : ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.exists_uniform_valuation_bound_of_is_algebraic (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.finite_support_mul_log_norm (l.S J) (l.t J) ((y J).step i) -
      Fin_101.eta_100 ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, compact_chart_density_gluing⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.finite_support_mul_log_norm (l.S J) (l.t J) U - Fin_101.eta_100 U * d.rational_matrix_weight_1 (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.log_norm_bot_eq_zero (l.word J), Fin_101.bottom_weight_eq_zero]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by
    simp [χ, d.finite_degree_top, show Fin_101.eta_100 (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.GeneratedSublattice (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.relative_subobject_weight ((exists_alg_closed_valuation_extension R 𝔘).disjoint_average_norm_dist_bounds (𝔘.cls U)) n.pt.1)) :=
    fun U hU => by
      obtain ⟨pure, rk⟩ := adjoin_rank_comparison R U hU
      rw [valuation_extension_class_eq R 𝔘 U hU, hn, ← neg_neg (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing _), Closed_1.relative_weight_shift pure mem,
        neg_mul, mul_comm, ← sub_eq_add_neg]
      exact ((relative_weight_comparison R h U hU).sub (rk.mul compact_chart_density_gluing)).congr fun J => by simp only [χ]; ring
  have h0 : (exists_alg_closed_valuation_extension R 𝔘).compact_chart_density_gluing n = 0 := by
    change R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0
    rw [hn, Closed_1.chart_density_shift _ mem]
    simp
  have main := tendsto_integral_rescaled_step 𝔘 (v := exists_alg_closed_valuation_extension R 𝔘) lim hl (scale_bounded_sequence_of_estimate hy) (by positivity)
    (hn ▸ (Closed_1.Bounded_1.mono hφ (le_abs_self φ)).exists_uniform_valuation_bound_of_is_algebraic (R.mem l) _) h0 bot top
  have diff : Tendsto (fun J => (d.rational_matrix_weight_1 (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using compact_chart_density_gluing.sub ha
  have sum := main.add (weighted_step_average (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [hl.local_factor_congruence, σ.eventually_scale_pos] with J blo_104 hu
  have hlo_200 : (lam J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 blo_104
  simp only [Mri_100.inv_nat_smul_step blo_104]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)),
    (hy J).2.1.integral_step_eq_sum_1 _ (bot J) (top J), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    smul_eq_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [χ]; field_simp; ring
theorem subobject_weight_estimate (hl : AuxiliarySizeBounds σ lam) {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) {r : ℕ → ℕ}
    (hy : ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.exists_uniform_valuation_bound_of_is_algebraic (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.finite_support_mul_log_norm (l.S J) (l.t J) ((y J).step i) -
      Fin_101.eta_100 ((y J).step i) * (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((exists_alg_closed_valuation_extension R 𝔘).b (exists_multiple_of_eigenvalue_mem 𝔘 lam y) n)) :=
  ultralimit_subspace_identity R 𝔘 hl h hy n hn (tendsto_const_nhds.congr'
    (σ.eventually_scale_pos.mono fun J hu => (mul_div_cancel_right₀ _ hu.ne').symm))
end SubspaceSequence
end Ari_102
