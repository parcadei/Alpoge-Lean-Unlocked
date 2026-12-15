import P.IsHypersurfacePresentation_M18356
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis)

def lattice_span_valuation_bound : Prop := ∃ e : ℕ, ∀ g r M (c₀ : FiniteRelationWitnesses g M), 64 ∣ M → 0 < M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), is_admissible_matrix.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c ∈ O) →
  (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : IntegralLieBracketBasis (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (lattice_span_locus_mono L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end is_admissible_matrix.galois_equivariant_correspondence_growth
