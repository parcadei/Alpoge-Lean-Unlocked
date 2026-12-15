module
public import P.PolynomialLocalCondition_M36394

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial w_arith.V.is_adapted_family

private theorem specialize_comp_eq_map {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem polynomial_specialization_criterion_2 : local_number_field_polynomial_bound := by
  refine ⟨?_, fun γ α R S _ _ f c g => specialize_comp_eq_map f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [auxiliary_relation_polynomial, map_rename, map_monomial]

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
