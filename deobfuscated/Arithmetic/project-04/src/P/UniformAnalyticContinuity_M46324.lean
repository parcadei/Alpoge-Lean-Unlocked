import P.ExistsValuationAdaptedCoordinates_M57778
import P.ExistsNonzeroCoeffExpansion_M84149
import P.FinrankAdjoinLeCardOfGaloisLabels_M86264

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.AlgebraicSubextensions
open IntermediateField GT Set
open DynamicalSetting_1 (base_field)

theorem lifted_constraint_subspace (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : extension_valuation_condition Ω R) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), IndependentTriple Ω R₀.val ∧ extension_valuation_condition q Ω₀ ∧ extension_valuation_condition Ω₀ R₀ ∧ GeometricReductionHypotheses Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, evaluate_relation_family, -, top, tr⟩ := IntermediateFieldBases_1.bounded_generated_family_transfer f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union evaluate_relation_family), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, IntermediateFieldBases_1.fg_top_adjoin_finite evaluate_relation_family, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.AdjoinTower.fg_of_le l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (exists_iterate_stable_prime_subset a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := adjugate_entry_mem (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (sub : parabolic_automorphism_condition) (down : mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : prime_arithmetic_condition) (pow : differential_span_height_comparison) (cmp : general_type_finite_sup_condition) (exists_independent_descent : number_field_prime_condition_16) (sum_range_mul_projector : valuation_relation_hypothesis) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q base_field] [Algebra.IsAlgebraic q base_field] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (g : GeneralType_1 Ω R) :
    ∃ n₀, ∀ n ≥ n₀, embedding_family_condition k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, h_arg_10841⟩ := lifted_constraint_subspace q g.1 exists_iterate_stable_prime_subset
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) exists_homogeneous_of_bounded_polynomial sub down exists_ring_model_of_product_independence pow exists_independent_descent sum_range_mul_projector cmp e R₀.val fr f f₀ h_arg_10841 exists_iterate_stable_prime_subset g

theorem uniform_analytic_continuity_1 : UniformBounds_1.adjoint_span_continuity_hypothesis := by
  intro exists_homogeneous_of_bounded_polynomial sub down exists_ring_model_of_product_independence pow cmp exists_independent_descent sum_range_mul_projector k Ω R _ _ _ _ _ _ _ _ exists_iterate_stable_prime_subset g
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) exists_homogeneous_of_bounded_polynomial sub down exists_ring_model_of_product_independence pow cmp exists_independent_descent sum_range_mul_projector ℚ exists_iterate_stable_prime_subset g
end UniformBounds_1.AlgebraicSubextensions
