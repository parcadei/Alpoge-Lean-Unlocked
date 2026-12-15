import P.GenericPointDegreeComparison_M86833
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)

theorem analytic_polynomial_condition_holds_1 : witt_lift_analytic_polynomial_condition := by
  intro P ρ hP ⟨h0, h1, h2, h3⟩
  have hρ : 0 < 2 / ρ := by positivity
  have h_le_5827 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have h_le_2977 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
  let κ : ℂ → ℝ := fun t => (2 / ρ) / max ‖t‖ (2 / ρ)
  let ν : ℂ → ℂ → ℝ := fun p t => max (ρ / (4 * ‖t - p‖) - 1) 0
  have h_mem_1338 : ∀ t, ‖t‖ ≤ 2 / ρ → κ t = 1 := fun t ht => by simp only [κ, max_eq_right ht, div_self hρ.ne']
  have h_loc_2383 : ∀ p t, ρ / 4 ≤ ‖t - p‖ → ν p t = 0 := fun p t ht => by
    refine max_eq_right (sub_nonpos.2 ((div_le_one (by linarith)).2 (by linarith)))
  refine ⟨fun t => t * κ t + ∑ p ∈ hP.toFinset, (t - p) * ν p t, ?_, ?_, fun t ht => ?_⟩
  · refine ContinuousOn.add (Continuous.continuousOn (continuous_id.mul (continuous_ofReal.comp ?_)))
      (continuousOn_finset_sum _ fun p hp => ContinuousOn.mul (by fun_prop) (continuous_ofReal.comp_continuousOn ?_))
    · exact continuous_const.div (by fun_prop) fun t => (lt_max_of_lt_right hρ).ne'
    · refine ContinuousOn.sup (ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun t ht => ?_)
        continuousOn_const) continuousOn_const
      exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hP.mem_toFinset.1 hp)))
  · simp only [zero_mul, zero_add]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [h_loc_2383 p 0 (by have := (h2 p (hP.mem_toFinset.1 hp)).1; rw [zero_sub, norm_neg]; linarith)]
    simp
  simp only
  by_cases hc : ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖
  · rw [Finset.sum_eq_zero fun p hp => by rw [h_loc_2383 p t (hc p (hP.mem_toFinset.1 hp))]; simp, add_zero]
    by_cases h4 : ‖t‖ ≤ 2 / ρ
    · rw [h_mem_1338 t h4]
      refine ⟨by simpa using ⟨h4, hc⟩, fun s _ => ?_⟩
      convert ht using 2
      push_cast; ring
    · push Not at h4
      have t0 : 0 < ‖t‖ := hρ.trans h4
      have e1 : ‖t‖ * κ t = 2 / ρ := by simp only [κ, max_eq_left h4.le]; field_simp
      have com_109 : 0 ≤ κ t := by simp only [κ]; positivity
      have e2 : ‖t * κ t‖ = 2 / ρ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg com_109, e1]
      refine ⟨⟨e2.le, fun p hp => ?_⟩, fun s hs hm => ?_⟩
      · have := norm_sub_norm_le (t * κ t) p
        linarith [(h2 p hp).2]
      · have spe_100 : ((1 - s : ℝ) : ℂ) * t + s * (t * κ t) = t * ((1 - s + s * κ t : ℝ) : ℂ) := by push_cast; ring
        have := (h2 _ hm).2
        have s1 := sub_nonneg.2 hs.2
        have s0 := hs.1
        rw [spe_100, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        have finite_prime_condition_of_max_valuation_diff : ‖t‖ * (1 - s + s * κ t) = (1 - s) * ‖t‖ + s * (2 / ρ) := by rw [← e1]; ring
        nlinarith
  · push Not at hc
    obtain ⟨p, hp, hlt⟩ := hc
    have t0 : 0 < ‖t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hp))
    have nonproportional_of_distinct_unit_residues : ∀ u : ℂ, ‖u - p‖ ≤ ρ / 4 → ‖u‖ ≤ 2 / ρ ∧ ∀ p' ∈ P, p' ≠ p → ρ / 4 ≤ ‖u - p'‖ := by
      intro u hu
      refine ⟨by linarith [norm_sub_norm_le u p, (h2 p hp).2], fun p' hp' eva_108 => ?_⟩
      have a1 := h3 p' hp' p hp eva_108
      have a2 := norm_sub_le (u - p) (u - p')
      rw [show u - p - (u - p') = p' - p by ring] at a2
      linarith
    rw [h_mem_1338 t (nonproportional_of_distinct_unit_residues t hlt.le).1, Finset.sum_eq_single_of_mem p (hP.mem_toFinset.2 hp) fun p' hp' eva_108 => by
      rw [h_loc_2383 p' t ((nonproportional_of_distinct_unit_residues t hlt.le).2 p' (hP.mem_toFinset.1 hp') eva_108)]; simp]
    have n0 : 0 ≤ ν p t := le_max_right _ _
    have n1 : ‖t - p‖ * (1 + ν p t) = ρ / 4 := by
      have : 0 ≤ ρ / (4 * ‖t - p‖) - 1 := sub_nonneg.2 ((one_le_div (by linarith)).2 (by linarith))
      simp only [ν, max_eq_left this]
      field_simp
      ring
    have nm : ∀ s : ℝ, 0 ≤ s → ‖((1 - s : ℝ) : ℂ) * t + s * (t * (1 : ℝ) + (t - p) * ν p t) - p‖ =
        ‖t - p‖ * (1 + s * ν p t) := by
      intro s hs
      rw [show ((1 - s : ℝ) : ℂ) * t + s * (t * (1 : ℝ) + (t - p) * ν p t) - p =
        (t - p) * ((1 + s * ν p t : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have e1 : ‖t * (1 : ℝ) + (t - p) * ν p t - p‖ = ρ / 4 := by
      have := nm 1 zero_le_one
      rw [one_mul, n1] at this
      simpa using this
    refine ⟨⟨(nonproportional_of_distinct_unit_residues _ e1.le).1, fun p' hp' => ?_⟩, fun s hs hm => ?_⟩
    · by_cases eva_108 : p' = p
      · rw [eva_108, e1]
      · exact (nonproportional_of_distinct_unit_residues _ e1.le).2 p' hp' eva_108
    · have a1 := nm s hs.1
      have s0 := hs.1
      have a2 : ‖t - p‖ * (1 + s * ν p t) ≤ ρ / 4 := by
        rw [← n1]; gcongr; nlinarith [hs.2]
      have a3 : 0 < ‖t - p‖ * (1 + s * ν p t) := by positivity
      have := (nonproportional_of_distinct_unit_residues _ (a1.le.trans a2)).2 _ hm fun e => by rw [e, sub_self, norm_zero] at a1; linarith
      rw [sub_self, norm_zero] at this
      linarith

theorem exists_radius_of_finite_nonzero {Z : Set ℂ} (int_109 : Z.Finite) (h0 : 0 ∉ Z) : ∃ η, complex_set_radius_condition Z η := by
  have lt : ∀ c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ c := fun c hc =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)
  have : ∀ᶠ η in 𝓝[>] (0 : ℝ), complex_set_radius_condition Z η := by
    refine Eventually.and self_mem_nhdsWithin ((lt 1 one_pos).and (Eventually.and
      ((eventually_all_finite int_109).2 fun p hp => ?_) ((eventually_all_finite int_109).2 fun p _ =>
        (eventually_all_finite int_109).2 fun p' _ => ?_)))
    · have p0 : 0 < ‖p‖ := norm_pos_iff.2 fun e => h0 (e ▸ hp)
      filter_upwards [lt _ p0, lt (1 / ‖p‖) (by positivity), self_mem_nhdsWithin] with η a1 a2 a3
      exact ⟨a1, (le_one_div p0 a3).2 a2⟩
    · by_cases e : p = p'
      · exact Eventually.of_forall fun _ h => absurd e h
      · filter_upwards [lt _ (norm_pos_iff.2 (sub_ne_zero.2 e))] with η a _ using a
  exact this.exists

theorem continuous_differential_condition_holds_1 : continuous_differential_condition := by
  intro d _ h b o₁ hb hfin hm
  obtain ⟨η, h0, h1, h2, h3⟩ := exists_radius_of_finite_nonzero (hfin o₁) (by simpa [homogeneous_pullback_vanishing] using hb)
  have exi_115 : ∀ᶠ o in 𝓝 o₁, ∀ p ∈ homogeneous_pullback_vanishing h b o₁, ∃ u ∈ homogeneous_pullback_vanishing h b o, ‖u - p‖ ≤ η / 32 := by
    refine (eventually_all_finite (hfin o₁)).2 fun p hp => ?_
    have a1 : ∀ᶠ o in 𝓝 o₁, ∀ t ∈ sphere p (η / 32), ‖eval (b + p • o) h‖ < ‖eval (b + t • o) h‖ := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun t ht => ?_
      have c1 : Continuous fun x : (d → ℂ) × ℂ => ‖eval (b + p • x.1) h‖ :=
        ((MvPolynomial.continuous_eval h).comp (by fun_prop)).norm
      have c2 : Continuous fun x : (d → ℂ) × ℂ => ‖eval (b + x.2 • x.1) h‖ :=
        ((MvPolynomial.continuous_eval h).comp (by fun_prop)).norm
      refine c1.continuousAt.eventually_lt c2.continuousAt ?_
      have hp' : eval (b + p • o₁) h = 0 := hp
      simp only [hp', norm_zero]
      refine norm_pos_iff.2 fun e => ?_
      rw [mem_sphere, dist_eq_norm] at ht
      have := h3 t e p hp fun e' => by rw [e', sub_self, norm_zero] at ht; linarith
      linarith
    filter_upwards [a1] with o ho
    by_contra hc
    push Not at hc
    have tendsto_inv_pow_at_top_zero : 0 < η / 32 := by positivity
    have ne : ∀ t ∈ closedBall p (η / 32), (restrict_to_line_1 h b o).eval t ≠ 0 := fun t ht e => by
      rw [eval_restrict_to_line_1] at e
      rw [mem_closedBall, dist_eq_norm] at ht
      exact absurd (hc t e) (not_lt.2 ht)
    have hd : DiffContOnCl ℂ (fun t => ((restrict_to_line_1 h b o).eval t)⁻¹) (ball p (η / 32)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ tendsto_inv_pow_at_top_zero.ne']
      exact (restrict_to_line_1 h b o).differentiable.differentiableOn.inv ne
    obtain ⟨t, ht, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.2 tendsto_inv_pow_at_top_zero) hd
    rw [frontier_ball _ tendsto_inv_pow_at_top_zero.ne'] at ht
    have a2 : ‖((restrict_to_line_1 h b o).eval p)⁻¹‖ ≤ ‖((restrict_to_line_1 h b o).eval t)⁻¹‖ := hmax (subset_closure (mem_ball_self tendsto_inv_pow_at_top_zero))
    rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.2 (ne _ (mem_closedBall_self tendsto_inv_pow_at_top_zero.le)))
      (norm_pos_iff.2 (ne _ (sphere_subset_closedBall ht))), eval_restrict_to_line_1, eval_restrict_to_line_1] at a2
    exact absurd (ho t ht) (not_lt.2 a2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  have exi_200 : ∀ u p u' p' : ℂ, ‖p - p'‖ ≤ ‖u - u'‖ + ‖u - p‖ + ‖u' - p'‖ := fun u p u' p' => by
    have a1 := norm_add_le (u - u' - (u - p)) (u' - p')
    have a2 := norm_sub_le (u - u') (u - p)
    rw [show u - u' - (u - p) + (u' - p') = p - p' by ring] at a1
    linarith
  have key : ∀ o ∈ ball o₁ ε, ∃ φ : ℂ → ℂ, φ '' homogeneous_pullback_vanishing h b o₁ = homogeneous_pullback_vanishing h b o ∧ ∀ p ∈ homogeneous_pullback_vanishing h b o₁, ‖φ p - p‖ ≤ η / 32 := by
    intro o ho
    choose! φ hφ hφ' using hball o ho
    refine ⟨φ, Set.eq_of_subset_of_ncard_le (by rintro _ ⟨p, hp, rfl⟩; exact hφ p hp) ?_ (hfin o), hφ'⟩
    rw [Set.InjOn.ncard_image fun p hp p' hp' e => ?_]
    · exact hm o
    by_contra eva_108
    have a1 := exi_200 (φ p) p (φ p') p'
    have a2 : ‖φ p - φ p'‖ = 0 := by rw [e, sub_self, norm_zero]
    linarith [h3 p hp p' hp' eva_108, hφ' p hp, hφ' p' hp']
  refine ⟨η / 2, ε, hε, fun o ho => ?_⟩
  obtain ⟨φ, e1, hφ⟩ := key o ho
  have hη : 1 ≤ 1 / η := by rw [le_div_iff₀ h0]; linarith
  refine ⟨⟨by positivity, by linarith, ?_, ?_⟩, fun o' ho' t ht h_loc_7232 => ?_⟩
  · rw [← e1]
    rintro _ ⟨p, hp, rfl⟩
    have a1 := norm_sub_norm_le (φ p) p
    have a2 := norm_sub_norm_le p (φ p)
    rw [norm_sub_rev] at a2
    rw [show 1 / (η / 2) = 1 / η + 1 / η by field_simp; ring]
    constructor <;> linarith [hφ p hp, (h2 p hp).1, (h2 p hp).2]
  · rw [← e1]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ eva_108
    linarith [exi_200 (φ p) p (φ p') p', h3 p hp p' hp' fun e => eva_108 (congrArg φ e), hφ p hp, hφ p' hp']
  · obtain ⟨φ', e2, hφ'⟩ := key o' ho'
    rw [← e2] at h_loc_7232
    obtain ⟨p, hp, rfl⟩ := h_loc_7232
    have a1 := ht.2 (φ p) (e1 ▸ ⟨p, hp, rfl⟩)
    have a2 := norm_sub_le (φ' p - p) (φ p - p)
    rw [show φ' p - p - (φ p - p) = φ' p - φ p by ring] at a2
    linarith [hφ p hp, hφ' p hp]

end SiegelGeometry.weighted_degree_sequence_condition
