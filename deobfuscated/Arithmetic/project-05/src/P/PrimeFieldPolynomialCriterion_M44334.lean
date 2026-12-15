import P.TrivialPolynomialReduction_M00775
import P.RankPreservingEvaluationBound_M59446

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory

private abbrev relation_subalgebra (K : Type) [Field K] {r n : ℕ} (S : Set (RelationTerm (exponent_vector r n))) :
    Subalgebra K (Pol_101 (Pol_101 K (exponent_vector r n)) (exponent_vector r n)) :=
  (MvPolynomial.mapAlgHom (σ := RelationTerm (exponent_vector r n)) (supported K S).val).range

private theorem exponent_vector_variable_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (RelationTerm (exponent_vector r n))}
    (hS : TrivialPolynomialReduction S) {u : RelationTerm (exponent_vector r n)} (hu : u ∈ S) :
    eventually_distance_bound_of_rationality p (exponent_vector r n) K (X u) ∈ relation_subalgebra K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ relation_subalgebra K S := fun t ht =>
    ⟨C ⟨X t, variable_mem_supported ht⟩, by simp⟩
  have hX : ∀ t, (X t : Pol_101 (Pol_101 K (exponent_vector r n)) (exponent_vector r n)) ∈ relation_subalgebra K S := fun t => ⟨X t, by simp⟩
  have hc : compare_local_sections p K u ∈ relation_subalgebra K S :=
    local_section_mem u (relation_subalgebra K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : eventually_distance_bound_of_rationality p (exponent_vector r n) K (X u) = compare_local_sections p K u + C (X u) + X u := by rw [compare_local_sections]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem prime_field_polynomial_criterion_1 : trivial_reduction_polynomial_relation_condition := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (relation_subalgebra K S).comap (eventually_distance_bound_of_rationality p (exponent_vector r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact exponent_vector_variable_mem p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = eventually_distance_bound_of_rationality p (exponent_vector r n) K F := hG
  change ((eventually_distance_bound_of_rationality p (exponent_vector r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end w_arith.MultivariatePolynomialCoefficients
