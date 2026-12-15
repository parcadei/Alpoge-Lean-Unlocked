import Mathlib
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

private def finite_set_potential_condition (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ etale_solution_det f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def indexed_monomial_value (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma continuous_at_outside_finset {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : finite_set_potential_condition S ψ) {t0 : ℂ} (exc_101 : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, h_arg_6294⟩ := hloc t0 exc_101
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, -⟩ := h_arg_6294 t0 (mem_ball_self hr)
  have eva_108 : hfin.toFinset.Nonempty := ⟨pair_eq_code_of_equality, hfin.mem_toFinset.2 eq_zero_of_rat_mul_integral⟩
  have heq : (fun t => hfin.toFinset.sup' eva_108 fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := h_arg_6294 t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply eva_108 fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma not_local_max_of_positive_laplacian (h_arg_2736 : smooth_action_condition_2) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : finite_set_potential_condition S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (h_loc_23120 : 0 < etale_solution_det G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro h_arg_3940
  obtain ⟨r, hr, 𝓕, -, hbound, h_arg_6294⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := h_arg_6294 z (mem_ball_self hr)
  obtain ⟨h_analytic_41, h_arg_3347, -⟩ := hbound f hf z (mem_ball_self hr)
  have h_loc_21269 : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [h_arg_3940, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := h_analytic_41.add (analyticAt_const.mul hG)
  have hneg := h_arg_2736.1 (fun w => f w + ε * G w) z hsum h_loc_21269
  rw [h_arg_2736.2.1 f G ε z h_analytic_41 hG] at hneg
  nlinarith [mul_pos hε h_loc_23120]

private lemma analytic_and_positive_det (h_arg_2736 : smooth_action_condition_2) {S : Finset ℂ} {c z : ℂ} (h_mem_158 : z ∉ S)
    (bounded_integral_weighted_coeff : z ≠ c) : AnalyticAt ℝ (indexed_monomial_value S c) z ∧ 0 < etale_solution_det (indexed_monomial_value S c) z := by
  obtain ⟨-, coefficient_linear_map_3, exh_100⟩ := h_arg_2736
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        etale_solution_det (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [etale_solution_det]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have h_loc_16434 : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, h_arg_6917⟩ := ih h_loc_16434
      obtain ⟨harnack_imaginary_part, polynomial_differentiation, -, -⟩ := exh_100 a z hza
      have h_loc_24996 : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [h_loc_24996]
      refine ⟨harnack_imaginary_part.add (analyticAt_const.mul hT), ?_⟩
      rw [coefficient_linear_map_3 _ _ _ _ harnack_imaginary_part hT, polynomial_differentiation, h_arg_6917]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S h_mem_158
  obtain ⟨hc1, nor_101, hi1, norm_inv_two_mul_i_le_one⟩ := exh_100 c z bounded_integral_weighted_coeff
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have h_loc_24996 : indexed_monomial_value S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [indexed_monomial_value]
    ring
  rw [h_loc_24996]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [coefficient_linear_map_3 _ _ _ _ hmid hi1, coefficient_linear_map_3 _ _ _ _ hS1 hc1, hS2, nor_101]
  linarith

private lemma eventually_lt_near_puncture {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (h_loc_23654 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * indexed_monomial_value S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, indexed_monomial_value S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [indexed_monomial_value, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have h_cont_117 : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (h_cont_117.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := h_loc_23654 a ha (ε / 2) (half_pos hε)
  have exh_100 : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, exh_100] with z coordinate_height_bound_one hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left coordinate_height_bound_one hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma eventually_lt_at_infinity {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (h_loc_18681 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * indexed_monomial_value S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have exh_100 : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [h_loc_18681 (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    exh_100.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have h_loc_544 : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have h_loc_11186 : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have hei_109 : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have height_linear_forms_le : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← h_loc_11186]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have bounded_integral_weighted_coeff : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have h_loc_332 : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have h_loc_18593 := mul_le_mul_of_nonneg_left h_loc_332 hcard
  have h_loc_17619 : indexed_monomial_value S c z ≤ -Real.log ‖z‖ + C := by
    unfold indexed_monomial_value
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left h_loc_17619 hε.le]

private lemma logarithmic_maximum_principle (h_arg_2736 : smooth_action_condition_2) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : finite_set_potential_condition S ψ)
    (h_loc_23654 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_loc_18681 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * indexed_monomial_value S c t ≤ ψ z + ε * indexed_monomial_value S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * indexed_monomial_value S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := eventually_lt_near_puncture hc h_loc_23654 hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ h_lt_109 hδ using hδ
  obtain ⟨local_pair_relation, -, hlo_118⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (eventually_lt_at_infinity c h_loc_18681 hε M)
  have h_le_8549 : ∀ z, M ≤ Φ z → ‖z‖ ≤ local_pair_relation := by
    intro z hz
    by_contra h
    refine (hlo_118 ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have h_loc_19040 : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (local_pair_relation + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have h_loc_12987 : ∀ z, z ∈ K ↔ ‖z‖ ≤ local_pair_relation + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have h_loc_20812 : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, bounded_integral_weighted_coeff, hza⟩ := (h_loc_12987 z).1 hz
    refine ⟨fun h_mem_158 => ?_, fun h_ne_zero_473 => ?_⟩
    · have h := hza z h_mem_158
      rw [sub_self, norm_zero] at h
      linarith [h_lt_109 z]
    · rw [h_ne_zero_473, sub_self, norm_zero] at bounded_integral_weighted_coeff
      linarith
  have backward_orbit_weight_2 : t ∈ K := by
    refine (h_loc_12987 t).2 ⟨by linarith [h_le_8549 t le_rfl], htc, fun a ha => ?_⟩
    have h := h_loc_19040 t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [h_lt_109 a]
  have h_loc_20511 : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (local_pair_relation + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨h_mem_158, bounded_integral_weighted_coeff⟩ := h_loc_20812 z hz
    exact ((continuous_at_outside_finset hloc h_mem_158).add (continuousAt_const.mul
      (analytic_and_positive_det h_arg_2736 h_mem_158 bounded_integral_weighted_coeff).1.continuousAt)).continuousWithinAt
  obtain ⟨z, hlo_158, h_arg_11476⟩ := h_loc_20511.exists_isMaxOn ⟨t, backward_orbit_weight_2⟩ hcont
  have h_loc_5860 : M ≤ Φ z := isMaxOn_iff.1 h_arg_11476 t backward_orbit_weight_2
  obtain ⟨h_mem_158, bounded_integral_weighted_coeff⟩ := h_loc_20812 z hlo_158
  obtain ⟨-, h_ne_zero_640, -⟩ := (h_loc_12987 z).1 hlo_158
  refine ⟨z, ?_, h_loc_5860⟩
  rcases h_ne_zero_640.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (local_pair_relation + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [h_le_8549 z h_loc_5860], h⟩, fun a ha => ?_⟩
    have h' := h_loc_19040 z h_loc_5860 a ha (fun hza => h_mem_158 (hza ▸ ha))
    linarith [h_lt_109 a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (h_loc_12987 w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have h_loc_12753 : IsLocalMax Φ z :=
    h_arg_11476.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := analytic_and_positive_det h_arg_2736 h_mem_158 bounded_integral_weighted_coeff
  exact not_local_max_of_positive_laplacian h_arg_2736 hloc h_mem_158 hG.1 hG.2 hε h_loc_12753

private lemma barrier_le_on_circle {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    indexed_monomial_value S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold indexed_monomial_value
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma logarithmic_growth_comparison (h_arg_2736 : smooth_action_condition_2) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : finite_set_potential_condition S ψ)
    (h_loc_23654 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (h_loc_18681 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨tendsto_inv_pow_at_top_zero, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_at_outside_finset hloc hc) (η / 2) (by positivity)
  obtain ⟨r, h_arg_1849⟩ : ∃ r, r = min (tendsto_inv_pow_at_top_zero / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := h_arg_1849 ▸ lt_min (by positivity) (by positivity)
  have exists_log_height_bound_of_monic : r ≤ ‖t - c‖ := h_arg_1849 ▸ (min_le_right _ _).trans (by linarith)
  have h_loc_8684 : r < tendsto_inv_pow_at_top_zero := h_arg_1849 ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, h_arg_7868⟩ : ∃ D, D = |B - indexed_monomial_value S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := h_arg_7868 ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := logarithmic_maximum_principle h_arg_2736 hloc h_loc_23654 h_loc_18681 hc hr hε ht exists_log_height_bound_of_monic
  have h_lt_119 : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact h_loc_8684)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * indexed_monomial_value S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ barrier_le_on_circle hz) hε.le
  have key : η / (2 * D) * (B - indexed_monomial_value S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - indexed_monomial_value S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - indexed_monomial_value S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, h_lt_119]

theorem analytic_tangent_condition_holds : analytic_tangent_condition := by
  intro h_arg_2736 S ψ hloc h_loc_23654 h_loc_18681 t ht t' ht'
  exact le_antisymm (logarithmic_growth_comparison h_arg_2736 hloc h_loc_23654 h_loc_18681 ht ht')
    (logarithmic_growth_comparison h_arg_2736 hloc h_loc_23654 h_loc_18681 ht' ht)

end SiegelGeometry.holds_for_admissible_forms
