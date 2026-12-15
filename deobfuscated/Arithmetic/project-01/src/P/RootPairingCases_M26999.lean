import Mathlib
import P.NumberFieldCoordinateConditions_M11339
import P.IsOpenMatrixCompatibility_M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace EllipticFunctionArithmetic.A.FiniteSumDerivative

theorem exists_differentiable_factor_of_finite_zeros (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ U ∧ f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ t, f t = (∏ z ∈ F, (t - z)) * g t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun t => by simp⟩
  | insert a F ha ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
    have haF := hF a (Finset.mem_insert_self a F)
    have hga : g a = 0 := by
      have h1 := hfg a
      rw [haF.2] at h1
      have hp : (∏ z ∈ F, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        rw [sub_eq_zero] at h
        subst h
        exact ha hz
      exact (mul_eq_zero.mp h1.symm).resolve_left hp
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hU.mem_nhds haF.1)).mpr hg, fun t => ?_⟩
    have h2 := sub_smul_dslope g a t
    rw [hga, sub_zero, smul_eq_mul] at h2
    rw [hfg t, Finset.prod_insert ha, ← h2]
    ring

theorem normalizing_factor_mul_eq_one (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : exists_aeval_compatible_specialization μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold exists_aeval_compatible_specialization
  exact one_div_mul_cancel (by positivity)

theorem sixteen_le_rpow (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have h_loc_9582 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end EllipticFunctionArithmetic.A.FiniteSumDerivative

namespace EllipticFunctionArithmetic.A

open EllipticFunctionArithmetic.A.FiniteSumDerivative

theorem root_pairing_trichotomy_of_linear_independence (h0 : closed_ball_cauchy_estimate) : root_pairing_trichotomy_2 := by
  intro μ κ ρ f ζ hρ differential_condition
  obtain ⟨hκ, hdiff, l, hl, dependent_of_height_axioms, noe_100⟩ := differential_condition
  set θ := exists_aeval_compatible_specialization μ κ with h_arg_9025
  have hθ : 0 < θ := specialization_bound_pos μ κ hκ
  have h_loc_5398 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := normalizing_factor_mul_eq_one μ κ hκ
  have hX := sixteen_le_rpow μ κ hκ
  have h_le_4756 : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, h_mem_2282, hTcard⟩ := Set.exists_subset_encard_eq h1
  have h_loc_12516 : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe h_loc_12516).exists_finset_coe
  have h_loc_4166 : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at h_loc_12516
    exact_mod_cast h_loc_12516
  have h_loc_4881 : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := h_mem_2282 (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := exists_differentiable_factor_of_finite_zeros f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(h_loc_4881 z hz).1], (h_loc_4881 z hz).2⟩)
  set M := κ * ‖complex_structure_intertwine l f ζ‖ * ρ ^ l with hM
  have h_le_2977 : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have h_loc_20819 : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have height_bound_prod : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← h_loc_4166, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (h_loc_4881 z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := noe_100 t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ h_le_2977]
    nlinarith [norm_nonneg (g t)]
  have combine_arithmetic_bounds : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact h_loc_20819
    · rw [closure_ball _ hρ.ne']
      exact ht
  have h_loc_18716 : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have height_bound_prod : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← h_loc_4166, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (h_loc_4881 z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul height_bound_prod (combine_arithmetic_bounds t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have h_lt_3 : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ h_lt_3
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) h_loc_18716 l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖complex_structure_intertwine l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖complex_structure_intertwine l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr dependent_of_height_axioms) (by positivity)
  have grading_compatibility_of_conjugation : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖complex_structure_intertwine l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖complex_structure_intertwine l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have ten_101 : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have h_loc_7837 : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h_loc_14414 : 0 < θ ^ l := pow_pos hθ l
  have h_le_516 : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at grading_compatibility_of_conjugation
    have h_loc_8506 : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := grading_compatibility_of_conjugation
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have h_lt_382 : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination h_loc_5398 / 16
  rw [h_lt_382] at h_le_516
  linarith

theorem root_pairing_cases : root_pairing_trichotomy_2 := root_pairing_trichotomy_of_linear_independence elliptic_differential_independence

end EllipticFunctionArithmetic.A
