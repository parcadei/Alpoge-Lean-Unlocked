import P.ExistsLocalEvaluationCharts_M18942
import P.TangentMinorCrossIdentity_M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {n : ℕ}

theorem exists_nearby_nonroot (field_tower_derivation_property_of_uniformity : BoundedSpecialization) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * tangent_minor_cross_identity Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ tangent_minor_cross_identity Δ ξ ≤ K * tangent_minor_cross_identity Δ ζ := by
  obtain ⟨c, hc, h⟩ := field_tower_derivation_property_of_uniformity n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := one_add_radical_bound_pos ξ
  have hζ' := one_add_radical_bound_pos ζ
  have hpos : 0 < tangent_minor_cross_identity Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((minor_pos_iff_eval_ne_zero Δ ξ).1 hpos)
  have hr : c * tangent_minor_cross_identity Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + exists_bounded_radical_certificate ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, tangent_minor_cross_identity]
    gcongr
    · exact one_le_one_add_radical_bound ξ
    · exact Nat.le_succ _
  have bounded_field_representation_one : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have h_loc_2946 : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (radical_bound_comparison bounded_field_representation_one) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [tangent_minor_cross_identity, tangent_minor_cross_identity, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + exists_bounded_radical_certificate ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem exists_uniform_differentiable_family_bound (sh : extend_family_off_zero_locus) (field_tower_derivation_property_of_uniformity : BoundedSpecialization) {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n}
    (hU : U.radial_contraction_condition) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.is_differentiable_function (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.evaluation_chart_condition (ball ξ r) σ → r ≤ c * tangent_minor_cross_identity U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, tangent_minor_cross_identity U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, h_le_8713⟩ := exists_nearby_nonroot field_tower_derivation_property_of_uniformity U.Δ
  obtain ⟨b, C, hC, hb⟩ := exists_uniform_weighted_bound hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * tangent_minor_cross_identity U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < tangent_minor_cross_identity U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨h_loc_8744, h_le_1770⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := exists_evaluation_chart_through_1 sh hU isOpen_ball (convex_ball ξ (c * tangent_minor_cross_identity U.Δ ξ))
    (fun z hz => (h_le_8713 ξ z hz).1) h_loc_8744 (h_le_1770.symm ▸ hs hξ)
  rw [h_le_1770] at e
  have heq : EqOn τ σ (ball ξ r) :=
    eq_on_of_preconnected sh hU (evaluation_chart_condition_mono hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have noe_100 : ∀ z ∈ ball ξ (c * tangent_minor_cross_identity U.Δ ξ), tangent_minor_cross_identity U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * tangent_minor_cross_identity U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (h_le_8713 ξ z hz).2
      _ = K ^ b * (tangent_minor_cross_identity U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * tangent_minor_cross_identity U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / tangent_minor_cross_identity U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ tangent_minor_cross_identity U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [noe_100 z hz, noe_100 ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ tangent_minor_cross_identity U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / tangent_minor_cross_identity U.Δ ξ ^ b / (c * tangent_minor_cross_identity U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
