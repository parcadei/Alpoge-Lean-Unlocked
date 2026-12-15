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

private theorem specialization_bound_1 (f : ℕ) : interpolate_at_node Λ nd y s f =
    ((Λ).Q f)⁻¹ • interpolate_filtration (nd.trans (one_point_embedding Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).coordinate_derivative_of_simple_root f s) := rfl

private theorem canonical_filtration_eq_interpolation_limit {x : BoundedLieFiltration M} (h : Tendsto (interpolate_at_node Λ nd y s) atTop (𝓝 x)) : canonical_lie_filtration p nd y s = x :=
  tendsto_nhds_unique (tendsto_finite_approximation p nd y s) h

theorem canonical_filtration_eq_interpolate {R : ℕ} (h : ∀ v, is_bounded_integral_filtration (y v) R) : canonical_lie_filtration p nd y s = interpolate_filtration nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [ThresholdIndexedPath.Q]
  have hr : ∀ t, (Λ).coordinate_derivative_of_simple_root 0 t = t := fun t => by simp [ThresholdIndexedPath.coordinate_derivative_of_simple_root]
  rw [canonical_filtration_eq_extension nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [exists_extension_matrix_data, hQ, hr, inv_one, one_smul, show nd.trans (one_point_embedding Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem canonical_filtration_congr {eq_zero_of_pairing_vanishes_1 : Fin k' ↪ OnePoint K} {y' : Fin k' → BoundedLieFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, eq_zero_of_pairing_vanishes_1 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : canonical_lie_filtration p eq_zero_of_pairing_vanishes_1 y' s = canonical_lie_filtration p nd y s := by
  refine canonical_filtration_eq_interpolation_limit p eq_zero_of_pairing_vanishes_1 y' s ((tendsto_finite_approximation p nd y s).congr fun f => ?_)
  rw [specialization_bound_1, specialization_bound_1, interpolate_filtration_congr (nd.trans (one_point_embedding Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem sum_pairing_le_filtration (u : BoundedLieFiltration M) : ∑ v, matrix_family_bilinear_form (y v) u ≤ matrix_family_bilinear_form (canonical_lie_filtration p nd y s) u := by
  have hip : ∀ {x : ℕ → BoundedLieFiltration M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => matrix_family_bilinear_form (x f) u) atTop (𝓝 (matrix_family_bilinear_form x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((MetricCone.continuous_bilinear_form_1 (X := BoundedLieFiltration M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (scaled_pair_sum_tendsto p (y v)))
    (hip (tendsto_finite_approximation p nd y s)) fun f => ?_
  simp only [specialization_bound_1, scaled_pair_sum, bilinear_form_smul_left, ← Finset.mul_sum]
  gcongr
  exact sum_pairing_le_interpolation _ _ _ _ u

theorem filtration_projection_eq_sum : (canonical_lie_filtration p nd y s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (y v).mul_volume_ball_le_lintegral_of_circle_average := by
  refine tendsto_nhds_unique ((Mri_100.continuous_projection_action.tendsto _).comp (tendsto_finite_approximation p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (Mri_100.continuous_projection_action.tendsto _).comp (scaled_pair_sum_tendsto p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, specialization_bound_1, scaled_pair_sum, Mri_100.residue_weight_eq_succ, interpolation_degree_eq_sum, Finset.mul_sum]

theorem filtration_level_independent (s' : OnePoint K) : (canonical_lie_filtration p nd y s).exists_computable_theta_level = (canonical_lie_filtration p nd y s').exists_computable_theta_level :=
  Mri_100.step_val_limit_equality (tendsto_finite_approximation p nd y s) (tendsto_finite_approximation p nd y s') fun f a => by
    rw [specialization_bound_1, specialization_bound_1, Mri_100.smul_step_bounds (inv_ne_zero (q_ne_zero_1 _ f)), Mri_100.smul_step_bounds (inv_ne_zero (q_ne_zero_1 _ f)),
      interpolation_step_value_independent]

theorem filtration_mono_1 (h : ∀ v, y v ≤ y' v) : canonical_lie_filtration p nd y s ≤ canonical_lie_filtration p nd y' s :=
  Mri_100.is_closed_submodule_le.mem_of_tendsto ((tendsto_finite_approximation p nd y s).prodMk_nhds (tendsto_finite_approximation p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, specialization_bound_1]
      exact Mri_100.filtration_smul_mono _ (interpolate_mono _ _ _ _ _ fun v => Mri_100.filtration_smul_mono _ (h v))

omit [Infinite K] in
private theorem filtration_fixed_of_le {x : BoundedLieFiltration M} {R R' : ℕ} (h : is_bounded_integral_filtration x R) (hR : R ≤ R') : filtration_eq_self_of_bounded R' x = x := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem bounded_filtration_int_shift {x : BoundedLieFiltration M} {R R' : ℕ} (h : is_bounded_integral_filtration x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    is_bounded_integral_filtration (x.represents_ultralimit_scalar_action q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [Mri_100.shift_step]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem canonical_filtration_translate {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (q : Fin k → ℤ) :
    canonical_lie_filtration p nd (fun v => (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f)) s = (canonical_lie_filtration p nd w s).represents_ultralimit_scalar_action (∑ v, q v / (Λ).Q f) := by
  have hQ := q_ne_zero_1 Λ f
  have sh : ∀ v, (Λ).Q f • (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f) = ((Λ).Q f • w v).represents_ultralimit_scalar_action (q v) := fun v => by
    rw [Mri_100.smul_filtration_shift hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, is_bounded_integral_filtration ((Λ).Q f • (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact bounded_filtration_int_shift (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := interpolate_shift (nd.trans (one_point_embedding Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).represents_ultralimit_scalar_action (q v / (Λ).Q f)) R _ ((Λ).coordinate_derivative_of_simple_root f s) q fun v => by
      rw [filtration_fixed_of_le (h v) le_rfl, filtration_fixed_of_le (hl v) le_rfl, sh]
  rw [canonical_filtration_eq_extension nd s h, canonical_filtration_eq_extension nd s (w := fun v => (w v).represents_ultralimit_scalar_action _) hl, exists_extension_matrix_data, exists_extension_matrix_data, key,
    Mri_100.smul_filtration_shift (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem tendsto_floor_mul_div (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem filtration_scalar_action (c : Fin k → ℝ) :
    canonical_lie_filtration p nd (fun v => (y v).represents_ultralimit_scalar_action (c v)) s = (canonical_lie_filtration p nd y s).represents_ultralimit_scalar_action (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (tendsto_floor_mul_div (c v)).comp (tendsto_scale_at_top_1 p)
  refine tendsto_nhds_unique (tendsto_lie_filtration p nd s fun v => Mri_100.tendsto_filtration_shift (scaled_pair_sum_tendsto p (y v)) (hc v)) ?_
  refine (Mri_100.tendsto_filtration_shift (tendsto_lie_filtration p nd s fun v => scaled_pair_sum_tendsto p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (canonical_filtration_translate p nd s (finite_ball_scaled_pair_sum _ f y) _).symm

theorem filtration_pair (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → BoundedLieFiltration M) : canonical_lie_filtration p nd y s = y 0 ⊞₂ y 1 :=
  canonical_filtration_eq_interpolation_limit p nd y s <| ((continuous_pair_add.tendsto _).comp
    ((scaled_pair_sum_tendsto p (y 0)).prodMk_nhds (scaled_pair_sum_tendsto p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, specialization_bound_1, interpolate_pair, smul_metric_cone_box, scaled_pair_sum]

theorem filtration_singleton (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → BoundedLieFiltration M) : canonical_lie_filtration p nd y s = y 0 :=
  canonical_filtration_eq_interpolation_limit p nd y s <| (scaled_pair_sum_tendsto p (y 0)).congr fun f => by rw [specialization_bound_1, interpolate_single]; rfl

theorem filtration_eq_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → BoundedLieFiltration M) : canonical_lie_filtration p nd y s = 0 :=
  canonical_filtration_eq_interpolation_limit p nd y s <| tendsto_const_nhds.congr fun f => by rw [specialization_bound_1, interpolate_filtration_empty, MetricCone.smul_zero_1]

theorem canonical_filtration_embedding {f R : ℕ} {w : Fin k → BoundedLieFiltration M} (h : FiniteSetWithZeroAndFinset Λ f w R) (e : ℕ) :
    canonical_lie_filtration p (nd.trans (one_point_embedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).coordinate_derivative_of_simple_root e s) = (Λ).Q e • canonical_lie_filtration p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, multiindex_condition_add, mul_comm]
  have hnd : (nd.trans (one_point_embedding Λ e)).trans (one_point_embedding Λ f) = nd.trans (one_point_embedding Λ (f + e)) :=
    Function.Embedding.ext fun v => (specialization_comp _ f e _).symm
  rw [canonical_filtration_eq_extension _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, canonical_filtration_eq_extension nd s h,
    ← extension_matrix_shift nd s h e]
  simp only [exists_extension_matrix_data, hQ, hnd, ← specialization_comp, smul_smul, multiindex_condition_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (q_ne_zero_1 _ e), one_mul]

theorem filtration_embedding_smul (e : ℕ) :
    canonical_lie_filtration p (nd.trans (one_point_embedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).coordinate_derivative_of_simple_root e s) = (Λ).Q e • canonical_lie_filtration p nd y s := by
  have hs : ∀ {x : ℕ → BoundedLieFiltration M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (MetricCone.continuous_smul_apply.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (tendsto_lie_filtration p _ _ fun v => hs (scaled_pair_sum_tendsto p (y v))) ?_
  exact (hs (tendsto_lie_filtration p nd s fun v => scaled_pair_sum_tendsto p (y v))).congr fun f =>
    (canonical_filtration_embedding p nd s (finite_ball_scaled_pair_sum _ f y) e).symm

omit [Infinite K] in
theorem specialization_eq_one_point_map (f : ℕ) : (Λ).coordinate_derivative_of_simple_root f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem filtration_action_invariant_1 [DecidableEq K] (γ : GL (Fin 2) K) {eq_zero_of_pairing_vanishes_1 : Fin k ↪ OnePoint K} (h : ∀ v, eq_zero_of_pairing_vanishes_1 v = γ • nd v) :
    canonical_lie_filtration p eq_zero_of_pairing_vanishes_1 y (γ • s) = canonical_lie_filtration p nd y s := by
  have hr : ∀ f t, (Λ).coordinate_derivative_of_simple_root f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).coordinate_derivative_of_simple_root f t := fun f t => by
    rw [specialization_eq_one_point_map, OnePoint.map_smul]
  refine canonical_filtration_eq_interpolation_limit p eq_zero_of_pairing_vanishes_1 y (γ • s) ((tendsto_finite_approximation p nd y s).congr fun f => ?_)
  rw [specialization_bound_1, specialization_bound_1, hr, interpolate_filtration_gl_action (nd.trans (one_point_embedding Λ f)) _ _ _ _ (eq_zero_of_pairing_vanishes_1 := eq_zero_of_pairing_vanishes_1.trans (one_point_embedding Λ f)) fun v => by
    change (Λ).coordinate_derivative_of_simple_root f (eq_zero_of_pairing_vanishes_1 v) = _ • (Λ).coordinate_derivative_of_simple_root f (nd v); rw [h, hr]]

theorem exists_bounded_ratio_submodule {M' : Fin_101.{0} K} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) :
    canonical_lie_filtration p nd (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (y v)) s = Fin_101.map_mem_cone_of_maps_generators φ hφ (canonical_lie_filtration p nd y s) :=
  canonical_filtration_eq_interpolation_limit p nd _ s <| ((Fin_101.isometry_cone_map φ hφ).continuous.tendsto _ |>.comp (tendsto_finite_approximation p nd y s)).congr
    fun f => by simp only [Function.comp_apply, specialization_bound_1, Fin_101.map_cone_smul, ← interpolate_map]

end Ari_102.PrimeLocalAnalysis.PolynomialMeasure
