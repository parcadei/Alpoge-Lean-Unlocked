module

public import P.ClosedFlatFamily_M82827
public import P.HolomorphicBoundOfPolynomialMul_M19270

@[expose] public section

open Finset Filter Topology

namespace Ari_102.FiniteContinuity

variable {P : Type} (G : MonotoneTensorFunctional P) (ι : double_block_equiv → P) (c : double_block_equiv)

noncomputable def integral_mul_sum_sub_pow_eq_zero : MonotoneTensorFunctional double_block_equiv := G.exi_108 fun p => ι (c + p)

noncomputable def local_estimate_of_continuous (s : ℝ) : MonotoneTensorFunctional double_block_equiv :=
  ((integral_mul_sum_sub_pow_eq_zero G ι c).exi_108 fun p => s • p).eval_weighted_homogeneous_scale |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem evaluation_section_rescale {s : ℝ} (hs : 0 < s) (x : IsCompatibleSplitIndex double_block_equiv) :
    (local_estimate_of_continuous G ι c s).val x = s⁻¹ * (integral_mul_sum_sub_pow_eq_zero G ι c).val (is_term_eval_section x.T fun v => s • x.y v) := by
  rw [local_estimate_of_continuous, MonotoneTensorFunctional.weighted_scale_apply, abs_of_pos hs]
  rfl

theorem analytic_matrix_bounds_local {O : GrowthScale} (h : G.dist_le_of_observable_family_close O) (s : ℝ) : (local_estimate_of_continuous G ι c s).dist_le_of_observable_family_close O :=
  MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 h _) _) _ _

theorem local_estimate_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : IsCompatibleSplitIndex double_block_equiv) :
    (local_estimate_of_continuous G ι c s).val (is_term_eval_section x.T fun v => t • x.y v) = t * (local_estimate_of_continuous G ι c (s * t)).val x := by
  rw [evaluation_section_rescale G ι c hs, evaluation_section_rescale G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set double_block_equiv}

theorem eventually_mem_theta_translate (hc : H ∈ 𝓝 c) (p : double_block_equiv) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem convex_radial_evaluation (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : IsCompatibleSplitIndex double_block_equiv) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (integral_mul_sum_sub_pow_eq_zero G ι c).val (is_term_eval_section x.T fun v => r • x.y v) ≤ r * (integral_mul_sum_sub_pow_eq_zero G ι c).val x := by
  have h := G.hol_100 x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.number_field_polynomial_of_local_data x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem local_estimate_le_global (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : IsCompatibleSplitIndex double_block_equiv) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (local_estimate_of_continuous G ι c r).val x ≤ (integral_mul_sum_sub_pow_eq_zero G ι c).val x := by
  rw [evaluation_section_rescale G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact convex_radial_evaluation G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem local_estimate_tendsto (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : IsCompatibleSplitIndex double_block_equiv) : ∃ a, Tendsto (fun s => (local_estimate_of_continuous G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => eventually_mem_theta_translate hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact MonotoneTensorFunctional.nonneg_of_invariant_approximation ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := local_estimate_le_global G hH (mem_of_mem_nhds hc) hι (is_term_eval_section x.T fun v => t • x.y v) (hmem ht) hr
  rw [local_estimate_smul G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (local_estimate_of_continuous G ι c s).val x ≤ (local_estimate_of_continuous G ι c t).val x
  rwa [evaluation_section_rescale G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem local_distance_eventually_eq (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : double_block_equiv) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (local_estimate_of_continuous G ι c s).d p q = dist p q := by
  filter_upwards [eventually_mem_theta_translate hc p, eventually_mem_theta_translate hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [local_estimate_of_continuous, integral_mul_sum_sub_pow_eq_zero, MonotoneTensorFunctional.scaled_distance_eq, MonotoneTensorFunctional.pullback_distance, MonotoneTensorFunctional.pullback_distance, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem integer_weight_of_local_limit (F : Flat) (h : ∀ x, Tendsto (fun s => (local_estimate_of_continuous G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.finsupp_integer_weight_compatibility := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.number_field_polynomial_of_local_data x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (local_estimate_smul G ι c hs ht x).symm

theorem limit_value_le_integral (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.finsupp_integer_weight_compatibility ∧ (∀ O, G.dist_le_of_observable_family_close O → F.dist_le_of_observable_family_close O) ∧
      ∀ x : IsCompatibleSplitIndex double_block_equiv, (∀ v, c + x.y v ∈ H) → F.val x ≤ (integral_mul_sum_sub_pow_eq_zero G ι c).val x := by
  choose f hf using local_estimate_tendsto G hH hc hι
  obtain ⟨F, rfl, orbit_height⟩ := MonotoneTensorFunctional.analytic_bounds_of_eventually (local_estimate_of_continuous G ι c) f hf
  have h_loc_12989 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (MonotoneTensorFunctional.tendsto_distance_of_pointwise hf p q)
      (tendsto_const_nhds.congr' ((local_distance_eventually_eq G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, h_loc_12989⟩, integer_weight_of_local_limit G _ hf, fun O hO => orbit_height O (.of_forall (analytic_matrix_bounds_local G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact local_estimate_le_global G hH (mem_of_mem_nhds hc) hι x hx hs

end Ari_102.FiniteContinuity
