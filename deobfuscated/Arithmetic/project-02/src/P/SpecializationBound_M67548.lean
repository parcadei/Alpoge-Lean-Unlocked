module

public import P.FiniteSetWithZeroAndFinset_M02811
import P.NormKroneckerEqMul_M07387

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMeasure
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → BoundedLieFiltration M) (s : OnePoint K)

theorem canonical_filtration_eq_interpolate {R : ℕ} (h : ∀ v, is_bounded_integral_filtration (y v) R) : canonical_lie_filtration p nd y s = interpolate_filtration nd y R s := by
  have entry_condition : (Λ).Q 0 = 1 := by rw [residue_size_eq_prime_pow, pow_zero]
  rw [canonical_filtration_eq_extension (p := p) (f := 0) (R := R) nd s (by simpa [FiniteSetWithZeroAndFinset, entry_condition] using h), exists_extension_matrix_data, entry_condition, inv_one, one_smul,
    ThresholdIndexedPath.specialization_zero_identity]
  exact interpolate_filtration_congr _ _ _ _ (.refl _) (fun v => ThresholdIndexedPath.specialization_zero_identity _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem canonical_filtration_congr {eq_zero_of_pairing_vanishes_1 : Fin k' ↪ OnePoint K} {y' : Fin k' → BoundedLieFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, eq_zero_of_pairing_vanishes_1 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : canonical_lie_filtration p eq_zero_of_pairing_vanishes_1 y' s = canonical_lie_filtration p nd y s := by
  have level : interpolate_at_node Λ eq_zero_of_pairing_vanishes_1 y' s = interpolate_at_node Λ nd y s := funext fun f => congrArg _ <|
    interpolate_filtration_congr _ _ _ _ e (fun v => congrArg ((Λ).coordinate_derivative_of_simple_root f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, MetricCone.smul_zero_1]
  rw [canonical_lie_filtration, level, canonical_lie_filtration]

theorem sum_pairing_le_filtration (u : BoundedLieFiltration M) : ∑ v, matrix_family_bilinear_form (y v) u ≤ matrix_family_bilinear_form (canonical_lie_filtration p nd y s) u := by
  have cont : Continuous fun x : BoundedLieFiltration M => matrix_family_bilinear_form x u := continuous_bilinear_form_1.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (scaled_pair_sum_tendsto p (y v)))
    ((cont.tendsto _).comp (tendsto_finite_approximation p nd y s)) fun f => ?_
  simp only [Function.comp_apply, scaled_pair_sum, interpolate_at_node, exists_extension_matrix_data, bilinear_form_smul_left, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pairing_le_interpolation ..) (by positivity)

theorem filtration_projection_eq_sum : (canonical_lie_filtration p nd y s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (y v).mul_volume_ball_le_lintegral_of_circle_average := by
  refine tendsto_nhds_unique ((Mri_100.continuous_projection_action.tendsto _).comp (tendsto_finite_approximation p nd y s))
    ((tendsto_finsetSum _ fun v _ => (Mri_100.continuous_projection_action.tendsto _).comp (scaled_pair_sum_tendsto p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, scaled_pair_sum, interpolate_at_node, exists_extension_matrix_data, Mri_100.residue_weight_eq_succ, interpolation_degree_eq_sum, Finset.mul_sum]

theorem filtration_level_independent (s' : OnePoint K) : (canonical_lie_filtration p nd y s).exists_computable_theta_level = (canonical_lie_filtration p nd y s').exists_computable_theta_level :=
  Mri_100.step_val_limit_equality (tendsto_finite_approximation p nd y s) (tendsto_finite_approximation p nd y s') fun f a => by
    simp only [interpolate_at_node, exists_extension_matrix_data, Mri_100.smul_step_bounds (inv_ne_zero (q_ne_zero_1 Λ f))]
    exact interpolation_step_value_independent ..

theorem filtration_mono_1 (h : ∀ v, y v ≤ y' v) : canonical_lie_filtration p nd y s ≤ canonical_lie_filtration p nd y' s :=
  Mri_100.is_closed_submodule_le.mem_of_tendsto ((tendsto_finite_approximation p nd y s).prodMk_nhds (tendsto_finite_approximation p nd y' s))
    (.of_forall fun _ => Mri_100.filtration_smul_mono _ (interpolate_mono _ _ _ _ _ fun v => Mri_100.filtration_smul_mono _ (h v)))

theorem canonical_filtration_translate {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (q : Fin k → ℤ) :
    canonical_lie_filtration p nd (fun v => (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f)) s = (canonical_lie_filtration p nd w s).represents_ultralimit_scalar_action (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (q_ne_zero_1 Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f) = ((Λ).Q f • w v).represents_ultralimit_scalar_action (q v) := fun v => by
    rw [Mri_100.smul_filtration_shift (q_ne_zero_1 Λ f), mul_div_cancel₀ _ ne]
  have eq_zero_of_grid_vanishing : FiniteSetWithZeroAndFinset Λ f (fun v => (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).represents_ultralimit_scalar_action (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [canonical_filtration_eq_extension nd s eq_zero_of_grid_vanishing, canonical_filtration_eq_extension nd s h, exists_extension_matrix_data, exists_extension_matrix_data, interpolate_shift _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(eq_zero_of_grid_vanishing v).filtration_eq_self_of_bounded, (h v).filtration_eq_self_of_bounded, scale], Mri_100.smul_filtration_shift (inv_ne_zero (q_ne_zero_1 Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendsto_floor_mul_div (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem filtration_scalar_action (c : Fin k → ℝ) :
    canonical_lie_filtration p nd (fun v => (y v).represents_ultralimit_scalar_action (c v)) s = (canonical_lie_filtration p nd y s).represents_ultralimit_scalar_action (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendsto_floor_mul_div (c v)).comp (tendsto_scale_at_top_1 p)
  refine tendsto_nhds_unique
    (tendsto_lie_filtration p nd s fun v => Mri_100.tendsto_filtration_shift (scaled_pair_sum_tendsto p (y v)) (lim v))
    ((Mri_100.tendsto_filtration_shift (tendsto_lie_filtration p nd s fun v => scaled_pair_sum_tendsto p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (canonical_filtration_translate p nd s (finite_ball_scaled_pair_sum Λ f y) _).symm

theorem filtration_pair (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → BoundedLieFiltration M) : canonical_lie_filtration p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendsto_finite_approximation p nd y s) (((continuous_pair_add.tendsto (y 0, y 1)).comp
    ((scaled_pair_sum_tendsto p (y 0)).prodMk_nhds (scaled_pair_sum_tendsto p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, scaled_pair_sum, interpolate_at_node, exists_extension_matrix_data, interpolate_pair, smul_metric_cone_box]

theorem filtration_singleton (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → BoundedLieFiltration M) : canonical_lie_filtration p nd y s = y 0 :=
  tendsto_nhds_unique (tendsto_finite_approximation p nd y s) ((scaled_pair_sum_tendsto p (y 0)).congr fun f => by
    simp only [scaled_pair_sum, interpolate_at_node, exists_extension_matrix_data, interpolate_single])

theorem filtration_eq_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → BoundedLieFiltration M) : canonical_lie_filtration p nd y s = 0 := by
  rw [canonical_filtration_eq_interpolate p nd y s (R := 0) (fun v => v.elim0), interpolate_filtration_empty]

theorem canonical_filtration_embedding {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (e : ℕ) :
    canonical_lie_filtration p (nd.trans (one_point_embedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).coordinate_derivative_of_simple_root e s) = (Λ).Q e • canonical_lie_filtration p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, multiindex_condition_add]
  have eq_zero_of_grid_vanishing : FiniteSetWithZeroAndFinset Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [canonical_filtration_eq_extension _ _ eq_zero_of_grid_vanishing, canonical_filtration_eq_extension nd s h, ← extension_matrix_shift nd s h e, exists_extension_matrix_data, exists_extension_matrix_data, multiindex_condition_add, mul_inv, mul_smul, scale_smul_inv_smul,
    ← specialization_comp]
  exact congrArg _ (interpolate_filtration_congr _ _ _ _ (.refl _) (fun v => (specialization_comp Λ f e _).symm)
    (fun v => (scale v).trans (by rw [multiindex_condition_add])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem filtration_embedding_smul (e : ℕ) :
    canonical_lie_filtration p (nd.trans (one_point_embedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).coordinate_derivative_of_simple_root e s) = (Λ).Q e • canonical_lie_filtration p nd y s := by
  have cont : Continuous fun x : BoundedLieFiltration M => (Λ).Q e • x :=
    MetricCone.continuous_smul_apply.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendsto_lie_filtration p _ _ fun v => (cont.tendsto _).comp (scaled_pair_sum_tendsto p (y v)))
    (((cont.tendsto _).comp (tendsto_lie_filtration p nd s fun v => scaled_pair_sum_tendsto p (y v))).congr fun f =>
      (canonical_filtration_embedding p nd s (finite_ball_scaled_pair_sum Λ f y) e).symm)

omit [Infinite K] in
theorem specialization_eq_one_point_map (f : ℕ) : (Λ).coordinate_derivative_of_simple_root f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [ThresholdIndexedPath.coordinate_derivative_of_simple_root, RingHom.coe_pow]
  rfl

theorem filtration_action_invariant_1 [DecidableEq K] (γ : GL (Fin 2) K) {eq_zero_of_pairing_vanishes_1 : Fin k ↪ OnePoint K} (h : ∀ v, eq_zero_of_pairing_vanishes_1 v = γ • nd v) :
    canonical_lie_filtration p eq_zero_of_pairing_vanishes_1 y (γ • s) = canonical_lie_filtration p nd y s := by
  have level : interpolate_at_node Λ eq_zero_of_pairing_vanishes_1 y (γ • s) = interpolate_at_node Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).coordinate_derivative_of_simple_root f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).coordinate_derivative_of_simple_root f t := fun t => by
      rw [specialization_eq_one_point_map, OnePoint.map_smul]
    rw [interpolate_at_node, interpolate_at_node, exists_extension_matrix_data, exists_extension_matrix_data, root, interpolate_filtration_gl_action (nd.trans (one_point_embedding Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).coordinate_derivative_of_simple_root f) (h v)).trans (root _)]
  rw [canonical_lie_filtration, level, canonical_lie_filtration]

theorem exists_bounded_ratio_submodule {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    canonical_lie_filtration p nd (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (y v)) s = Fin_101.map_mem_cone_of_maps_generators φ hφ (canonical_lie_filtration p nd y s) := by
  refine tendsto_nhds_unique (tendsto_finite_approximation p nd _ s)
    ((((Fin_101.isometry_cone_map φ hφ).continuous.tendsto _).comp (tendsto_finite_approximation p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, interpolate_at_node, exists_extension_matrix_data, Fin_101.map_cone_smul, ← interpolate_map]

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure
