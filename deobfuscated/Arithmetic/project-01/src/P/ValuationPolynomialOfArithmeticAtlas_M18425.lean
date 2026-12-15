import P.IntegralValuationPresentation_M93984
import P.IsIntegralOfPrimeLocalTests_M13409

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties_1.B
theorem valuation_polynomial_of_arithmetic_atlas : ArithmeticAtlasHypotheses → derivation_maps_subring_into_valuation_ring := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases DominatesAckermann.split o.finite_bounds_of_algebraic_bounds fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have hle_121 := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := DominatesAckermann.integral_and_residue_independent E hle_121 o.dvd_of_frequently_pow_dvd fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, exists_monic_division_degree_bound, valuation_specialization_of_integral_generator⟩ := DominatesAckermann.exp_bound_of_based_comparison o.dvd_of_frequently_pow_dvd o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have exists_ring_maps_with_nilpotent_images : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have successor_subspace : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => exists_ring_maps_with_nilpotent_images _]
    exact hle_121
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := DominatesAckermann.valuation_specialization E hL o.derivation_of_leibniz_1 f2 exists_monic_division_degree_bound (by rwa [Function.update_self]) (fun j => (hle_121 _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact successor_subspace i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, exists_ring_maps_with_nilpotent_images]
      exact successor_subspace j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, exists_ring_maps_with_nilpotent_images]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (DominatesAckermann.algebraic_independent_of_adjoin_eq_top hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, DominatesAckermann.analytic_bound_of_arithmetic_data ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, fun s m => ?_, fun D h a => valuation_specialization_of_integral_generator (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := curve_point_bound_of_auxiliary_bounds (algebraMap K L s) (by rwa [exists_ring_maps_with_nilpotent_images])
    rw [exists_ring_maps_with_nilpotent_images] at this
    exact this
end ProjectiveVarieties_1.B
