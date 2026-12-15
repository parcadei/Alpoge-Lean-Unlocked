import P.ExistsPowBound_M37232
import P.PolynomialEliminationCondition_M53675
import P.ActionAndInverseUniformBounds_M34976
import P.ProjectionOfGeneralPosition_M92730
import P.MemPlaceIdealIff_M15591
import P.ValuationAevalEqOneMap_M30243
import P.BoundedPow_M62002
import P.PolynomialRelationOfAnalyticBounds_M60696
set_option autoImplicit false
noncomputable section
section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
theorem exp_bound_of_log_bound : segment_estimate_of_transverse_separation → polynomial_elimination_condition_3 := by
  intro exists_generators_with_coordinate_ratios R₀ hR
  refine ⟨80804, PolynomialMatrix_4.valuation_comparison_of_relations hR (PolynomialMatrix_4.Le.hei_100 (by norm_num) (PolynomialMatrix_4.Le.add (PolynomialMatrix_4.Le.bounded_projection_nat_cast le_rfl) (PolynomialMatrix_4.Le.bounded_projection_nat_cast le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY h_loc_24771 hρ ht hk => ?_⟩
  have h_le_5827 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have finite_prime_condition_of_max_valuation_diff : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have eta_pos : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have le_one_sub_inv_mul : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) h_le_5827) h_le_5827
      have iterate_two_pow_le_ack : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have h_loc_20683 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → ArithmeticHypotheses (complex_pair_condition P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact exists_generators_with_coordinate_ratios P a u η _ x k₁ hP hn hu eta_pos (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := exists_generators_with_coordinate_ratios P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) eta_pos
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have pri_108 : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → complex_pair_condition P s s' := fun s s' hs hd => by
    refine complex_pair_of_dist_le hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have four_tuple_coordinates : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, h_loc_1105⟩ := projection_of_general_position hP (fun p => p.im - t.im) η eta_pos
  obtain ⟨i, hi, h_mem_676⟩ := projection_of_general_position hP (fun p => p.re) η eta_pos
  have hy := small j hj
  have hx := small i hi
  have frame_residual : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy frame_residual h_loc_1105
  generalize 2 * i * η = x at hx x0 h_mem_676
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg frame_residual]
  have mem_succ_of_bounded_iteration : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have inu_100 := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : complex_pair_condition P t (t + y * I) := pri_108 _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := h_loc_20683 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using h_loc_1105 p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have mul_vec_eq_zero_of_det_ne_zero := h_loc_20683 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using h_mem_676 p hp)
    (by linarith) (abs_le.2 ⟨by linarith [inu_100.1], by linarith [inu_100.2]⟩)
  have determinant_product_equations_of_pos : complex_pair_condition P 0 x := pri_108 _ _ four_tuple_coordinates (by rw [zero_sub, norm_neg, mem_succ_of_bounded_iteration]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at mul_vec_eq_zero_of_det_ne_zero
  exact ((((arithmetic_hypotheses_one_iff.2 s1).trans s2).trans (mul_vec_eq_zero_of_det_ne_zero.symm complex_pair_condition.symm)).trans (arithmetic_hypotheses_one_iff.2 (determinant_product_equations_of_pos.symm _ _))).generic_point_degree_comparison hk₂
    (pri_108 _ _ four_tuple_coordinates (by rw [sub_self, norm_zero]; positivity))
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
theorem polynomial_comparison_of_stabilizer_lift : holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.analytic_continuity_condition_33 → valuation_subring_extension_condition → polynomial_elimination_condition_3 → stabilizer_lift_compatibility → joined_points_relation_chain → polynomial_growth_condition_55 := by
  classical
  intro deriv_eq_sub_base_value polynomial_condition_after_extension move two cont_diff_at_smul_fderiv_apply polynomial_continuation_holds R₀ hR
  obtain ⟨C, bounded_constant, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 1) bounded_constant)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_loc_24771 hρ h_mem_439 ⟨q₀, hq₀⟩ hj => ?_⟩
  have commuting_span_involution_bound : IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := polynomial_continuation_holds g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ exists_invariant_of_bounded_degree S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [exists_invariant_of_bounded_degree]
  let act := principal_open_action deriv_eq_sub_base_value hc hH b o
  let el : exists_invariant_of_bounded_degree S b o Set.univ → HasComplexityBound g := fun p => ⟨p.1.1, infDist p.1.1 (homogeneous_pullback_vanishing h b o), fun t => (σ p.1 t).1⟩
  let r : exists_invariant_of_bounded_degree S b o Set.univ → exists_invariant_of_bounded_degree S b o Set.univ → Prop := fun p q =>
    complex_pair_condition (homogeneous_pullback_vanishing h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : exists_invariant_of_bounded_degree S b o Set.univ) s, ArithmeticHypotheses (complex_pair_condition (homogeneous_pullback_vanishing h b o)) k x.1.1 s →
      ∃ y : exists_invariant_of_bounded_degree S b o Set.univ, y.1.1 = s ∧ ArithmeticHypotheses r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, arithmetic_zero_iff_eq.1 hs, arithmetic_zero_iff_eq.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_place_ideal_iff hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, pol_110, -, combined_bound_eq⟩ := h_mem_439 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (exists_invariant_of_bounded_degree S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : exists_invariant_of_bounded_degree S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) pol_110, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : exists_invariant_of_bounded_degree S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := cont_diff_at_smul_fderiv_apply Γ (exists_invariant_of_bounded_degree S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_loc_24771 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' commuting_span_involution_bound hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := combined_bound_eq q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨extend_with_witnesses, G2⟩ := key
  have adj : ∀ x y, r x y → SplitLieQuotient (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, ArithmeticHypotheses r k f₀ (γ • x) → ArithmeticHypotheses SplitLieQuotient (k + 1) (el f₀) ((el x).map (act_on_analytic_coordinates γ.1)) :=
    fun k γ x a => chain_succ_iff.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (extend_with_witnesses.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : EquivariantFiltrationFamily g e => act_on_analytic_coordinates γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}
theorem determinant_product_of_solution : coefficientNorm_1 → nondegenerate_matrix_conditions → action_and_inverse_uniform_bounds := by
  intro l1 exists_square_decomposition_of_quartic g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ exi_130 g, ∀ x, 0 ≤ norm_kernel_descent τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : GermExpressionBound g) (x : power_series_order_ideal g → ℝ), integral_matrix_over_ring ℝ γ *ᵥ (integral_matrix_over_ring ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one, one_mulVec]
  have int_109 : ∀ (γ : GermExpressionBound g) (B : ℝ), has_normalized_inverse_data B (integral_matrix_over_ring ℝ γ) → has_normalized_inverse_data B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 hg₀)
    refine PolynomialMatrix_4.le_exp_bound_of_le (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ x, normalized_inverse_of_bound τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => quadratic_norm_descent_bound l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hle_121 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨int_109 _ _ ?_, int_109 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hle_121 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hle_121 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change norm_kernel_descent _ _ ≤ κ * norm_kernel_descent _ _ ∧ norm_kernel_descent _ _ ≤ κ * norm_kernel_descent _ _
    rw [← hx γ x, norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ' hτ']
    exact hE _
  · have e : complex_of_rooted_direction_system τ' = J (Fin g) ℝ * finite_type_of_open_fiber_point τ' := by
      unfold finite_type_of_open_fiber_point
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine normalized_inverse_mul_symplectic _ _ (normalized_inverse_data_of_pos_def _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← norm_kernel_single]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (kernel_norm_single_le τ B h i) (by linarith))
  · refine quadratic_norm_descent_bound l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : norm_kernel_descent τ _ ≤ κ * norm_kernel_descent τ' _ := (hE (integral_matrix_over_ring ℝ γ *ᵥ x)).2
    rw [e, norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine quadratic_norm_descent_bound l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
theorem bounded_range_of_theta_integral : eliminant_differential_continuity_condition → integer_polynomial_root_and_separation_bounds → analytic_map_differential_bound → analytic_extension_condition_3 → two_point_test_equivalence_bound := by
  classical
  intro scaled_ball_mean_le_integral sep res exists_small_nonvanishing_neighborhood R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, eva_108⟩ := exists_small_nonvanishing_neighborhood d h X hX hS h0
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := auxiliary_power_bounds_1 X Z hX int_109
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have tan_101 : (0 : ℝ) < q := (Real.exp_pos _).trans_le tangent_size_one_of_height_axioms
  have module_condition_of_extension : 0 < q := by exact_mod_cast tan_101
  have h_loc_1915 : (q : ℂ) ≠ 0 := by exact_mod_cast module_condition_of_extension.ne'
  have h_loc_19606 : (q : ℝ) ≤ Real.exp Z := rat_norm_inv_two_le_one.trans (Real.exp_le_exp.2 (by linarith))
  have map_zeta_ratio : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have h_mem_2089 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ matrix_point_compatibility,
      eval (difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) y u) (complexify_polynomial_1 h) ≠ 0 := by
    intro y hy u hu
    refine eva_108 y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ tan_101]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tangent_size_one_of_height_axioms (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_loc_1915]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using map_zeta_ratio
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos tan_101, int_109, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) rat_norm_inv_two_le_one tan_101.le (Real.exp_pos _).le
  have analytic_polynomial_condition_of_special_linear := h_mem_2089 _ (mem_ball_self hε) I (by simp [matrix_point_compatibility])
  obtain ⟨hfin, D, hD0, h_le_2598, hD⟩ := scaled_ball_mean_le_integral _ _ _ analytic_polynomial_condition_of_special_linear
  have exists_weighted_homogeneous_monic_relation : ((complexify_polynomial_1 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, h_le_8258⟩ := exists_bounded_nat_eval_ne_zero D hD0
  have h_loc_14404 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((complexify_polynomial_1 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_le_2598
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, h_mem_2089, hD, h_le_8258, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) exists_weighted_homogeneous_monic_relation, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ h_le_8258 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [homogeneous_pullback_vanishing, complexify_polynomial_1]
  · obtain ⟨f, hf1, hf2, h_loc_17662⟩ := res _ h X Z q A (fun i => o i) hS module_condition_of_extension h_loc_19606 fun i => ⟨hA i, by simpa using h_loc_14404 i⟩
    simp only [Int.cast_natCast, ← hb] at h_loc_17662
    have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      have := h_loc_17662 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_loc_1915) analytic_polynomial_condition_of_special_linear this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero eq_zero_of_rat_mul_integral)
      (Polynomial.natDegree_X_mul eq_zero_of_rat_mul_integral).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 polynomial_bound_by_sixth_power)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ eight_mul_sq_le_add_three_cube) (by positivity))
      push_cast
      gcongr
    have abv_100 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ homogeneous_pullback_vanishing (complexify_polynomial_1 h) (difference_eq_sum_self_pairings (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, h_loc_17662, show eval _ (complexify_polynomial_1 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => abv_100 p p' (h7 p hp) (h7 p' hp')⟩
    · have := abv_100 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact analytic_polynomial_condition_of_special_linear (by simpa [homogeneous_pullback_vanishing] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 mixed_sum_le_cube)))
  · have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_loc_15488 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_loc_17958 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 power_growth_estimate_of_le_pow)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) map_zeta_ratio
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_368]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_368.le
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_368]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_ne_zero_368, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_ne_zero_368.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul h_loc_19606 (h_loc_14404 i) (by positivity) (by positivity)) h_loc_17958 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_ne_zero_368.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}
theorem exists_common_power_bound_1 (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem differential_extension_of_residue_data : holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.continuous_derivative_bound_3 → holds_for_admissible_forms.differential_extension_condition_2 → com_125 → linear_map_analytic_condition → polynomial_growth_condition_55 → analytic_differential_hypothesis_2 → analytic_matrix_condition_17 → analytic_derivative_hypothesis_2 → minor_function_space → local_fiber_equivalence_mod_three → analytic_differentiability_condition_3 → two_point_test_equivalence_bound → analytic_differential_principle → even_theta_parameter_criterion → interpolation_polynomial_degree_condition := by
  classical
  intro deriv_eq_sub_base_value _ differential_extension_condition_holds specializes_of_normalized_monomials homogeneous_frobenius_lift short valuation_aeval_eq_one_map ch constant_prod_pow_pred_eq_one exists_integral_commutator_expansion mab_100 ind bp h_arg_10584 pro_100 g c₀ R₀ hR hg₀ h_arg_7392
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := exists_common_power_bound_1 c₁ C c₀
  obtain ⟨_, -, decode_assignment⟩ := valuation_aeval_eq_one_map g
  obtain ⟨_, -, E2⟩ := valuation_aeval_eq_one_map (g + g)
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 2) b₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 h_arg_7392)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun d e _ _ X h S Γ ρ hX log_height_le_of_size_bound hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hc X hX
  have hF := pro_100 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, eva_108, hD, ho, hfin, hnon, hcard, hsep, log_height_rat_cast_le_1⟩ :=
    bp d h X hX log_height_le_of_size_bound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := eva_108 a (mem_ball_self hε) I identity_mem_compatible
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_6454 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_loc_2816, hc0, hR, hk, h_loc_17868, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_6454))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (differential_extension_condition_holds _ _ e _ S Γ hS hcon.nonempty _ hb)
    (homogeneous_frobenius_lift _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_le_5584 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have matrix_geometry_identity : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_loc_19596 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_6203 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_924 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_loc_19596 h_le_6203 h_le_924 n1
  generalize X ^ c = W at n1 power_growth_estimate_of_le_pow ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_le_5871 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_loc_4741 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prime_measure_eq_4 := (pow_and_sq_le_exp k 0 V h_loc_19596 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, wed_100⟩ := h_arg_10584 g
  have han : ∀ j (D : Set (invariant_forms_submodule (g + g))), AnalyticOnNhd ℂ (invariant_form_block j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = pair_invariant_forms fun j => invariant_form_block j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (wed_100 v).1]
  have hm : ∀ p ∈ S, ∀ j, invariant_form_block j p.2.1 ∈ weight_submonoid g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, invariant_form_block j (act_on_analytic_coordinates γ.1 p.2.1) = act_on_analytic_coordinates (ρ j γ) (invariant_form_block j p.2.1) := fun p hp γ j => by
    have := ((wed_100 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (wed_100 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (invariant_form_block j p.2.1)) (sym (invariant_form_block j q.2.1)) := fun p hp q hq κ hκ =>
    ((wed_100 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨h_loc_13854, h₀⟩ := h_loc_17868 0 (mem_ball_self h_loc_2816.1)
  obtain ⟨ε', hε', h_loc_19040⟩ := mab_100 _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_loc_11986 := eva_108 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : difference_eq_sum_self_pairings r y I ∈ ball (difference_eq_sum_self_pairings r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_le_2507, h_loc_19016⟩ := exists_integral_commutator_expansion _ d e _ S Γ X r y hS hH hO h_loc_11986
  obtain ⟨T₀, hT₀, hTS, h_loc_20086⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, PolynomialIdentityWitness S r y β ∧ β I = exists_rational_matrix_polynomials γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', spe_100⟩ := h_loc_19040 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_le_2507 I identity_mem_compatible _ (hS.der_100 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_loc_2816).1 a' hst).2.1
    rw [hc0, e0] at e2
    have finite_prime_condition_of_max_valuation_diff := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) spe_100).2.2.2.1 γ
    rw [← sym_action_eq deriv_eq_sub_base_value γ _ (hH _ hq'), ← sym_action_eq deriv_eq_sub_base_value γ _ (hH _ hq)] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.der_100 γ hγ _ hq'))).2 _ h_loc_4741 e2).2.2.1 3 _ zero_le_three finite_prime_condition_of_max_valuation_diff
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.der_100 γ hγ _ hq))).2 _ (by linarith) integral_polynomial_hypothesis_of_aux_conditions).2.1 _ prime_measure_eq_4
  choose β γ hγ hβ h_mem_2042 h_loc_3863 using h1
  have h2 := fun i => (h_loc_19016 _ (hβ i)).2
  choose eve_101 T hT hp0 hpX hper using h2
  have hM := fun i j => constant_prod_pow_pred_eq_one g (eve_101 i) (fun u => invariant_form_block j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analytic_on_nhd_fst (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (invariant_form_block j (a₀.β 0)) ∈ exi_130 g := hm _ h₀
  have hsa : ∀ v ∈ weight_submonoid g, ∀ δ : GermExpressionBound g, arithmeticAction_1 δ.1 (sym v) ∈ exi_130 g := fun v wed_100 δ => by
    rw [← sym_action_eq deriv_eq_sub_base_value δ v wed_100]
    exact ((deriv_eq_sub_base_value g).2.2.2 δ v wed_100).2.1
  have h_loc_12685 : (a₀.map (invariant_form_block false)).projective_chart_valuation_estimate :=
    (((ch _ 0 a₀ h_loc_2816).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, eve_101, fun i => ⟨T i, hT i⟩, _, a₀.map (invariant_form_block false), fun j => sym (invariant_form_block j (a₀.β 0)),
    ⟨hind, hr, h_loc_11986, hT₀, hβ, fun β' hβ' => ?_, h_le_2507, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_loc_12685, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_loc_17958 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I identity_mem_compatible
    obtain ⟨δ, hδ, hmem⟩ := h_loc_20086 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_loc_19016 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_2042, Equiv.symm_apply_apply, ← action_mul_apply_of_mem_weight_submonoid deriv_eq_sub_base_value _ _ _ (hH _ hq), inverse_matrix_transform_cancel deriv_eq_sub_base_value _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_loc_2816).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_loc_12685).1 _ s1).1).2.1 ((a₀.map (invariant_form_block false)).map (act_on_analytic_coordinates (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := h_loc_17868 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (specializes_of_normalized_monomials _ Unit SplitLieQuotient (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((specializes_of_normalized_monomials _ Unit SplitLieQuotient (fun _ _ => True) k 1 _ _ (a₀.map (invariant_form_block false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (act_on_analytic_coordinates δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_loc_2816).1 _ hδ).2.1
    rw [hc0] at e2
    have spe_100 : Eqv (2 ^ k) (sym (invariant_form_block j (a₀.β 0))) (sym (invariant_form_block j (act_on_analytic_coordinates δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.der_100 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_action_eq deriv_eq_sub_base_value _ _ (hm _ h₀ j)] at spe_100
    exact (((decode_assignment _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h_loc_4741 spe_100).2.1 _
      (le_trans (by linarith) (prime_measure_eq_4.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := h_loc_17868 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rat_cast_le_1 m Q hQ h_loc_17958)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rat_cast_le_1 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_action_eq deriv_eq_sub_base_value α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 power_growth_estimate_of_le_pow)
  · have hI := (hβ i).2 I identity_mem_compatible
    have e1 : Eqv (Real.exp V) (sym (invariant_form_block j (a₀.β 0))) (sym (invariant_form_block j (β i I).1)) := hE _ h₀ _ hI _ (h_loc_3863 i) j
    have h_mem_2399 : sym (invariant_form_block j (β i I).1) ∈ exi_130 g := hm _ hI j
    have hp := (pow_and_sq_le_exp k (eve_101 i) V h_loc_19596 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ eve_101 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((decode_assignment _ (hs₀ j)).2.2.2 _ h_mem_2399).2 _ hV1 e1
    have h_le_4700 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((decode_assignment _ h_mem_2399).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have spe_100 := (((decode_assignment _ h_mem_2399).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have finite_prime_condition_of_max_valuation_diff := (((decode_assignment _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_le_4700 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le spe_100
      exact (((decode_assignment _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_le_4700 hV1) finite_prime_condition_of_max_valuation_diff).2.1 _ hVW
    · have e2 := (((decode_assignment _ h_mem_2399).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((eve_101 i : ℝ) - 2)]) hp)
      exact (((decode_assignment _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_le_4700 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ h_le_5871
end SiegelGeometry.weighted_degree_sequence_condition
end
