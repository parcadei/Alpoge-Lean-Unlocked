import P.ConstantProdPowPredEqOne_M78394
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem analytic_on_pairing_difference {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (difference_eq_sum_self_pairings r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem pairing_difference_add_nat {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : difference_eq_sum_self_pairings r y (u + m) = difference_eq_sum_self_pairings r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem action_mul_apply_of_mem_weight_submonoid (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) {e : Type} (γ δ : GermExpressionBound g) (q : EquivariantFiltrationFamily g e) (hq : q.1 ∈ weight_submonoid g) :
    exists_rational_matrix_polynomials (γ * δ) q = exists_rational_matrix_polynomials γ (exists_rational_matrix_polynomials δ q) := Prod.ext (((deriv_eq_sub_base_value g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem inverse_matrix_transform_cancel (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) {e : Type} (γ : GermExpressionBound g) (q : EquivariantFiltrationFamily g e) (hq : q.1 ∈ weight_submonoid g) : exists_rational_matrix_polynomials γ⁻¹ (exists_rational_matrix_polynomials γ q) = q := by
  rw [← action_mul_apply_of_mem_weight_submonoid deriv_eq_sub_base_value _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((deriv_eq_sub_base_value g).2.2.1 _ hq) rfl

theorem add_nat_mem (u : ℂ) (hu : u ∈ matrix_point_compatibility) (m : ℕ) : u + m ∈ matrix_point_compatibility := by simpa [matrix_point_compatibility] using hu
theorem identity_mem_compatible : I ∈ matrix_point_compatibility := by simp [matrix_point_compatibility]

theorem analytic_on_nhd_fst {e : Type} [Fintype e] {β : ℂ → EquivariantFiltrationFamily g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem exists_integral_commutator_expansion : minor_function_space_of_analytic_hypotheses := by
  classical
  intro deriv_eq_sub_base_value tensor_valuation_bound analytic_condition_after_extension uniq g d e _ _ h S Γ X r y hS hH hO eva_108
  have hact : ∀ β, PolynomialIdentityWitness S r y β → ∀ γ ∈ Γ, PolynomialIdentityWitness S r y fun u => exists_rational_matrix_polynomials γ (β u) := fun β hβ γ hγ =>
    ⟨(((tensor_valuation_bound g).2.2 γ).1.comp (analytic_on_nhd_fst hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.der_100 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', PolynomialIdentityWitness S r y β → PolynomialIdentityWitness S r y β' → ∀ u ∈ matrix_point_compatibility, β u = β' u → Set.EqOn β β' matrix_point_compatibility :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ matrix_point_compatibility (difference_eq_sum_self_pairings r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_on_pairing_difference r y matrix_point_compatibility).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I identity_mem_compatible e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_condition_after_extension g _ e h S Γ hS _ (analytic_on_pairing_difference r y matrix_point_compatibility) eva_108 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, szp_100⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, exists_rational_matrix_polynomials γ (β (I + j)) ∈ T := fun j =>
    szp_100 _ (by rw [← pairing_difference_add_nat r y I j]; exact hβ.2 _ (add_nat_mem _ identity_mem_compatible j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, exists_rational_matrix_polynomials (γ j) (β (I + j)) = exists_rational_matrix_polynomials (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => add_nat_mem u hu m,
      fun u hu => by rw [← pairing_difference_add_nat r y u m]; exact hβ.2 _ (add_nat_mem u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (add_nat_mem _ identity_mem_compatible j) ?_
    rw [action_mul_apply_of_mem_weight_submonoid deriv_eq_sub_base_value _ _ _ (hH _ (hβ.2 _ (add_nat_mem _ identity_mem_compatible j))), e0, inverse_matrix_transform_cancel deriv_eq_sub_base_value _ _ (hH _ (hβ.2 _ (add_nat_mem _ identity_mem_compatible _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → exists_rational_matrix_polynomials (γ j) (β (I + j)) = exists_rational_matrix_polynomials (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β (u + m) = exists_rational_matrix_polynomials T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => exists_rational_matrix_polynomials (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem mab_100 : local_analytic_condition_1 := by
  intro _ tensor_valuation_bound polynomial_differentiation _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, combine_arithmetic_bounds⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have h_loc_2816 : HasComplexityBound.projective_chart_valuation_estimate ⟨0, 2, fun t => act_on_analytic_coordinates γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((tensor_valuation_bound g).2.2 γ).1.comp (analytic_on_nhd_fst hf) fun t ht => hH _ (combine_arithmetic_bounds _ (hl t ht)),
      fun t ht => hH _ (hS.der_100 γ hγ _ (combine_arithmetic_bounds _ (hl t ht)))⟩
  have := polynomial_differentiation g _ h_loc_2816 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨exists_rational_matrix_polynomials γ (σ b), hS.der_100 γ hγ _ (combine_arithmetic_bounds b (mem_ball_self hr)), ?_⟩
  have e1 : q = exists_rational_matrix_polynomials γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end SiegelGeometry.weighted_degree_sequence_condition
