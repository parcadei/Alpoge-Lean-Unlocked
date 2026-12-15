import P.InseparableResidueComparison_M45289
import P.TangentMinorCrossIdentity_M04967

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties_1.E

theorem intermediate_valuation_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → witt_lift_valuation_extension_condition := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, WittCoordinateLift G x → power_series_evaluation_condition (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, local_section_continuity_condition.adjoin_generator_comparison o.gen o.finite_field_condition_9 hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (MatrixPolynomial_1.eval_reindexed_polynomial_matrix (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (idempotent_lift_bound (G ∘ ι) κ (μ i) (X m)))
      (fun i j => local_section_continuity_condition.sum_eval_partial_derivatives o.gen o.cramer o.finite_field_condition_9 hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.finite_field_condition_9 N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => local_section_continuity_condition.tangent_minor_cross_identity o.gen h (on x hx) w hw⟩⟩

end ProjectiveVarieties_1.E
