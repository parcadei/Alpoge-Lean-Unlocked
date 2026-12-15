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
  rw [local_estimate_of_continuous, MonotoneTensorFunctional.weighted_scale_apply, abs_of_pos hs]; rfl

theorem local_estimate_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : IsCompatibleSplitIndex double_block_equiv) :
    (local_estimate_of_continuous G ι c s).val (is_term_eval_section x.T fun v => t • x.y v) = t * (local_estimate_of_continuous G ι c (s * t)).val x := by
  simp only [evaluation_section_rescale G ι c hs, evaluation_section_rescale G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set double_block_equiv}

theorem eventually_mem_theta_translate (hc : H ∈ 𝓝 c) (p : double_block_equiv) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem local_estimate_le_global (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : IsCompatibleSplitIndex double_block_equiv) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (local_estimate_of_continuous G ι c r).val x ≤ (integral_mul_sum_sub_pow_eq_zero G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.hol_100 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.number_field_polynomial_of_local_data x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [evaluation_section_rescale G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem local_estimate_tendsto (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : IsCompatibleSplitIndex double_block_equiv) : ∃ a, Tendsto (fun s => (local_estimate_of_continuous G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => eventually_mem_theta_translate hc (x.y v))
  have mono : MonotoneOn (fun s => (local_estimate_of_continuous G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := local_estimate_le_global G hH (mem_of_mem_nhds hc) hι (is_term_eval_section x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [local_estimate_smul G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [evaluation_section_rescale G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (local_estimate_of_continuous G ι c s).nonneg_of_invariant_approximation x⟩⟩

theorem local_distance_eventually_eq (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : double_block_equiv) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (local_estimate_of_continuous G ι c s).d p q = dist p q := by
  filter_upwards [eventually_mem_theta_translate hc p, eventually_mem_theta_translate hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [local_estimate_of_continuous, MonotoneTensorFunctional.scaled_distance_eq, integral_mul_sum_sub_pow_eq_zero, MonotoneTensorFunctional.pullback_distance, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem integer_weight_of_local_limit (F : Flat)
    (h : ∀ x, Tendsto (fun s => (local_estimate_of_continuous G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.finsupp_integer_weight_compatibility := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.number_field_polynomial_of_local_data x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (is_term_eval_section x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (local_estimate_smul G ι c hs ht x).symm

theorem limit_value_le_integral (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.finsupp_integer_weight_compatibility ∧ (∀ O, G.dist_le_of_observable_family_close O → F.dist_le_of_observable_family_close O) ∧
      ∀ x : IsCompatibleSplitIndex double_block_equiv, (∀ v, c + x.y v ∈ H) → F.val x ≤ (integral_mul_sum_sub_pow_eq_zero G ι c).val x := by
  choose f hf using local_estimate_tendsto G hH hc hι
  obtain ⟨F, rfl, hF⟩ := MonotoneTensorFunctional.analytic_bounds_of_eventually (local_estimate_of_continuous G ι c) f hf
  have distance_eq_dist : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (MonotoneTensorFunctional.tendsto_distance_of_pointwise hf p q)
    (tendsto_const_nhds.congr' ((local_distance_eventually_eq G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, distance_eq_dist⟩, integer_weight_of_local_limit G ⟨F, distance_eq_dist⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 (MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact local_estimate_le_global G hH (mem_of_mem_nhds hc) hι x hx hr

end Ari_102.FiniteContinuity
