import P.ExistsGluedResidueData_M63090
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem finite_place_chordal_distance_properties.proj {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : ConePolynomialSystem S) (z : S) : ‖h.H z‖ ≤ ‖z‖ := by
  have e : h.H * h.H = h.H := by
    have := congrArg (h.H * ·) h.split
    simpa only [mul_add, add_mul, ← mul_assoc, h.HD, h.mul_deriv_eq_zero, zero_mul, add_zero, mul_one] using this
  have h1 : ‖h.H z‖ ^ 2 ≤ ‖z‖ * ‖h.H z‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.split_lie_quotient_2 z (h.H z), ← Module.End.mul_apply h.H h.H, e]
    exact re_inner_le_norm _ _
  rcases (norm_nonneg (h.H z)).eq_or_lt with z0 | p
  · rw [← z0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [← sq]) p

theorem finite_place_chordal_distance_properties.exists_exponential_counting_parameters {B T s δ : ℝ} (constantZero_1 : 0 ≤ B) (s0 : 0 ≤ s) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 4) (hT : T ≤ 2 * δ * B)
    (hs : s ≤ 7 / 3 * δ ^ 2 * B) : (T + s) ^ 2 ≤ T ^ 2 + 20 * δ ^ 3 * B ^ 2 := by
  have p : 0 ≤ δ ^ 3 * B ^ 2 := by positivity
  have h1 : T * s ≤ 2 * δ * B * (7 / 3 * δ ^ 2 * B) := mul_le_mul hT hs s0 (by positivity)
  have h2 : s * s ≤ 7 / 3 * δ ^ 2 * B * (7 / 3 * δ ^ 2 * B) := mul_le_mul hs hs s0 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right d1 p
  nlinarith

theorem group_estimate_of_polynomial_presentation : BoundedPolynomialPresentation → submodule_norm_bound := by
  intro exists_etale_chart_auxiliary S _ _ h h₁ P P' x x' A A' δ N β w hβ hw
  obtain ⟨s1, n1⟩ := exists_etale_chart_auxiliary S h h₁ P P' x x' A A' δ N β hβ
  obtain ⟨s2, power_growth_estimate_of_le_pow⟩ := exists_etale_chart_auxiliary S h.flat_condition_transpose h₁.flat_condition_transpose _ _ _ _ _ _ δ N.flat_condition_transpose β hβ
  have d0 := N.nonneg
  have d1 := N.small
  have constantZero_1 := norm_nonneg β
  have t0 : ∀ (g : ConePolynomialSystem S) B, g.term B 0 β = β := fun g B => by simp [ConePolynomialSystem.term]
  have lv : ∀ (X Y : Module.End ℂ S) u, ‖u‖ ≤ valuation_nat_cast_eq_one_of_ne_zero X Y u := fun X Y u => by
    unfold valuation_nat_cast_eq_one_of_ne_zero
    linarith [norm_nonneg (X u), norm_nonneg (Y u)]
  obtain ⟨v, wed_100⟩ : ∃ v, v = h.flat_condition_transpose.term A' 1 β := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = h.term A 1 β := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = h.G (A' β) := ⟨_, rfl⟩
  have a1 : h.D ν = -v := by
    rw [wed_100, hν]
    simp [ConePolynomialSystem.term, ConePolynomialSystem.flat_condition_transpose]
  have a2 : A' β = -h.D' v := by
    have e : h.D' (h.flat_condition_transpose.term A' 1 β) = -A' (h.flat_condition_transpose.term A' 0 β) := (s2 0).1
    rw [wed_100, e, t0, neg_neg]
  have a3 : h.H v = 0 := by
    rw [wed_100]
    exact (s2 0).2.2.1
  have le_one_sub_inv_mul : ‖v‖ ≤ δ * ‖β‖ := by
    rw [wed_100]
    exact ((lv _ _ _).trans (s2 1).2.2.2).trans_eq (by rw [pow_one])
  have def_100 : h.H u = 0 := by
    rw [hu]
    exact (s1 0).2.2.1
  have par_102 : ‖u‖ ≤ δ * ‖β‖ := by
    rw [hu]
    exact ((lv _ _ _).trans (s1 1).2.2.2).trans_eq (by rw [pow_one])
  have iterate_two_pow_le_ack : h.D' ν = 0 := by
    have c : h.D' * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D' := by
      rw [mul_add, add_mul, ← mul_assoc h.D' h.D' h.D, mul_assoc h.D h.D' h.D', h.sq', zero_mul, mul_zero, add_zero, zero_add, mul_assoc]
    rw [hν, ← Module.End.mul_apply h.D' h.G, (h.comm h.D' c).2.eq, Module.End.mul_apply, a2, map_neg, ← Module.End.mul_apply h.D' h.D', h.sq']
    simp
  have iterate_ack_le_higher_ack : h.H ν = 0 := by
    rw [hν, ← Module.End.mul_apply h.H h.G, h.lie_matrix_subgroup]
    rfl
  have a7 : ‖A ν‖ ≤ δ * ‖v‖ := by
    have g := h.field_tower_derivation_property_of_uniformity ν
    have b := N.bound ν
    rw [iterate_ack_le_higher_ack, sub_zero, a1, iterate_two_pow_le_ack, norm_neg, norm_zero, add_zero] at g
    rw [valuation_nat_cast_eq_one_of_ne_zero, a1, iterate_two_pow_le_ack, norm_neg, norm_zero, add_zero] at b
    have g' := mul_le_mul_of_nonneg_left g d0
    have : (h.γ + 1) * ‖A ν‖ ≤ (h.γ + 1) * (δ * ‖v‖) := by linarith
    exact le_of_mul_le_mul_left this (by linarith [h.gamma_nonneg])
  have coordinate_eq_zero_of_single_mem_span : ∀ z, h.H z = 0 → ⟪β, z⟫_ℂ = 0 := fun z hz => by
    have := h.split_lie_quotient_2 β z
    rwa [hβ, hz, inner_zero_right] at this
  have iterate_ack_six_le_ack_eight : ⟪β, A ν⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← N.shift.relative_quotient.symm β ν, a2, inner_neg_left, h.adj.symm v ν, a1, inner_neg_right, neg_neg]
  have hierarchy_le_of_domain_vector : ⟪u, v⟫_ℂ = 0 := by
    have e := h.adj.symm u ν
    rw [a1, inner_neg_right, show h.D' u = 0 by rw [hu]; exact (s1 1).2.1, inner_zero_left] at e
    exact neg_eq_zero.1 e.symm
  have mem_succ_of_bounded_iteration : ‖x' β‖ ^ 2 = ‖x β‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (x' β), ← inner_self_eq_norm_sq (𝕜 := ℂ) (x β), N.shift.adj β, N.shift.adj.symm β,
      ← Module.End.mul_apply x x', ← Module.End.mul_apply x' x, N.shift.normal.eq]
  have polynomial_bound_by_sixth_power : ‖v‖ ^ 2 = ‖x' β‖ ^ 2 - ‖h.H (x' β)‖ ^ 2 := by
    rw [wed_100, power_growth_estimate_of_le_pow]
    simp [ConePolynomialSystem.flat_condition_transpose]
  rw [← hu] at n1
  have r : ∀ n, h.H (∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β) = 0 ∧
      ‖∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β‖ ≤ 4 / 3 * (δ ^ 2 * ‖β‖ - δ ^ (n + 1 + 1) * ‖β‖) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih.1, (s1 (n + 1)).2.2.1, add_zero]
      refine ⟨rfl, (norm_add_le _ _).trans ?_⟩
      have h1 := (lv _ _ _).trans (s1 (n + 1 + 1)).2.2.2
      have h2 := mul_le_mul_of_nonneg_right d1 (show 0 ≤ δ ^ (n + 1 + 1) * ‖β‖ by positivity)
      have h3 := ih.2
      rw [pow_succ' δ (n + 1 + 1), mul_assoc]
      linarith
  refine le_of_tendsto' (((tendsto_add_atTop_iff_nat 2).2 hw).norm.pow 2) fun n => ?_
  obtain ⟨tendsto_inv_pow_at_top_zero, r1⟩ := r n
  have e : ∑ k ∈ Finset.range (n + 2), h.term A k β = β + (u + ∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', t0, zero_add, ← hu]
    abel
  show ‖h₁.H (∑ k ∈ Finset.range (n + 2), h.term A k β)‖ ^ 2 ≤ _
  rw [e]
  generalize ∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β = R at tendsto_inv_pow_at_top_zero r1
  have k : h₁.H (β + (u + R)) = h₁.H (β + (u + v + (R - A ν))) := by
    have z : h₁.H (h₁.D ν) = 0 := by
      rw [← Module.End.mul_apply h₁.H h₁.D, h₁.HD]
      rfl
    rw [N.analytic_fraction_derivation, LinearMap.add_apply, a1] at z
    rw [show β + (u + v + (R - A ν)) = β + (u + R) - (-v + A ν) by abel, map_sub, z, sub_zero]
  have c1 := pow_le_pow_left₀ (norm_nonneg _) (finite_place_chordal_distance_properties.proj h₁ (β + (u + v + (R - A ν)))) 2
  have c2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u + v) (R - A ν)) 2
  have curve_point_vanishing_of_fiber_hypotheses := norm_add_sq (𝕜 := ℂ) u v
  rw [hierarchy_le_of_domain_vector, map_zero] at curve_point_vanishing_of_fiber_hypotheses
  rw [norm_add_sq (𝕜 := ℂ) β, inner_add_right, inner_add_right, inner_sub_right, coordinate_eq_zero_of_single_mem_span u def_100, coordinate_eq_zero_of_single_mem_span v a3, coordinate_eq_zero_of_single_mem_span R tendsto_inv_pow_at_top_zero, iterate_ack_six_le_ack_eight, zero_add, zero_add,
    zero_sub, map_neg, inner_self_eq_norm_sq] at c1
  have integer_ring_criterion_of_saturation := finite_place_chordal_distance_properties.exists_exponential_counting_parameters (T := ‖u + v‖) constantZero_1 (norm_nonneg (R - A ν)) d0 d1 (by linarith [norm_add_le u v]) (by
    have h1 := norm_sub_le R (A ν)
    have h2 := mul_le_mul_of_nonneg_left le_one_sub_inv_mul d0
    have h3 : 0 ≤ δ ^ (n + 1 + 1) * ‖β‖ := by positivity
    linarith)
  rw [k]
  linarith

end SmoothHypersurfaces_1.centralizes_rational_vector
