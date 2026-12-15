import P.IntegralMatrixHypotheses_M67406
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.PolynomialExpressionBoundMapOfMonomial_M83412
import P.TrdegOfIndependentCoordinatePolynomial_M86379
import P.DistLeOfRareResidueError_M37024

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuedSubspace
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set Filter
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem CartierOperatorData InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily exists_map_of_projective_relations valuation_lifting_condition_holds_1)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2 (derivation_residue_set_mul derivation_residue_set_algebra_map)
open DynamicalSetting_1 (base_field)

theorem weierstrass_invariants_and_torsion_mem {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  { prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem exists_fraction_of_adjoin_eq {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : OrthogonalTripotentDecomposition z D) : DifferentialGeneratingSystem z D := ⟨h.dual, h.tb.1, h.fin, h.coefficient_property_of_finite_expansion⟩

theorem weighted_dot_difference (fix : UniformBounds_1.valuation_extension_hypothesis_5) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformBounds_1.submodule_rank_condition := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_mem_2487 ht hD _ _ W hW m hm N ρ E V K D' h' definable_iterate_growth_bounds lt restricted_exponent_type ch vanishing_of_monomial_relations ld
  have := weierstrass_invariants_and_torsion_mem h_mem_2487
  have := weierstrass_invariants_and_torsion_mem h'.fg
  obtain ⟨D₀, h₀⟩ := (exists_homogeneous_of_bounded_polynomial base_field Ω h_mem_2487 τ t ht).1.exists
  have := Module.Finite.iff_fg.2 definable_iterate_growth_bounds
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold LocalMatrixAlgebraData IntegralMatrixHypotheses at ld
  unfold filtered_span_condition IntegralMatrixHypotheses at vanishing_of_monomial_relations
  unfold IntegralMatrixHypotheses
  filter_upwards [vanishing_of_monomial_relations, ld, (exists_map_of_projective_relations W hW base_field Ω).1, (exists_map_of_projective_relations W hW base_field R).1, ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.eventually_prime, (valuation_lifting_condition_holds_1 W hW Ω R).2 τ t D₀ (exists_fraction_of_adjoin_eq h₀),
    (valuation_lifting_condition_holds_1 W hW R R).2 _ _ D' (exists_fraction_of_adjoin_eq h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : InseparableResidueComparison ≤ atTop),
    (exists_map_of_projective_relations W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 def_101 ist_100 pp shifted_commutator_sandwich_eq_zero mul_106 exi_138 sum_vanishes_iff_on_uniqueness_sets _ C j J hC hp blo_104
  replace c1 := c1 C j J hC hp blo_104
  replace c2 := c2 C j J hC hp blo_104
  obtain ⟨⟨_⟩, _, _⟩ := def_101
  obtain ⟨⟨_⟩, -⟩ := ist_100
  obtain ⟨E₀, f₀, -⟩ := shifted_commutator_sandwich_eq_zero
  obtain ⟨Δ, f, hΔ⟩ := mul_106
  have : IsScalarTower (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_compatible_lie_extension.exists_bounded_representative_2 _ c
    rw [← derivation_residue_set_algebra_map, ← derivation_residue_set_algebra_map, ← derivation_residue_set_algebra_map, ← IsScalarTower.algebraMap_apply]
  have specialize_integer_variables : derivation_residue_set (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) ∘ derivation_residue_set (W Ω p) ∘ t) (derivation_residue_set (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact derivation_residue_set_algebra_map _
    · rfl
  rw [specialize_integer_variables] at f hC
  have polynomial_eval_at_point : disjoint_average_norm_dist_bounds (W Ω p) (W R p) V = span _ (range (derivation_residue_set (W R p) ∘ g)) :=
    (congrArg (disjoint_average_norm_dist_bounds (W Ω p) (W R p)) hg.symm).trans (sum_vanishes_iff_on_uniqueness_sets.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have combine_algebra_blocks : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → derivation_residue_set _ a * derivation_residue_set _ b ∈ disjoint_average_norm_dist_bounds (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, derivation_residue_set_mul p q⟩
  refine fix p (RationalSymplecticTransport (W base_field p)) (RationalSymplecticTransport (W Ω p)) (RationalSymplecticTransport (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (disjoint_average_norm_dist_bounds _ _ E) (disjoint_average_norm_dist_bounds _ _ V) (fun i => disjoint_average_norm_dist_bounds _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono restricted_exponent_type)) (fun i hi v wed_100 η hη => ?_) c1 c2
  · rw [polynomial_eval_at_point]
    exact fg_span (finite_range _)
  · rw [polynomial_eval_at_point]
    exact ((finrank_range_le_card (derivation_residue_set (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((exists_map_of_projective_relations W hW Ω R).2.1 p _ _).1 wed_100
    obtain ⟨η, e1, e2, rfl⟩ := ((exists_map_of_projective_relations W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨combine_algebra_blocks v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨combine_algebra_blocks (hΔ _ v v2).1 e2 (a2 a).1, combine_algebra_blocks v2 (hΔ _ η e2).1 (a2 a).2⟩

end UniformBounds_1.ValuedSubspace
