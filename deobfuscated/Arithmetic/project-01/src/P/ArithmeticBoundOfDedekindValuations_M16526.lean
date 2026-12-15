import P.BihomogeneousAtlasHypotheses_M32477
import P.AlgebraicIndependentOfAdjoinEqTop_M63234
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open MvPolynomial IntermediateField ProjectiveVarieties_1.B.DifferentiableFieldMaps in
theorem arithmetic_bound_of_dedekind_valuations : DedekindValuationHypotheses → polynomial_size_arithmetic_bound_1 := by
  intro _ N n K _ χ 𝓘 h
  classical
  let Ω := AlgebraicClosure K
  let Q := fun (P : Ideal (MvPolynomial (Fin (n + 1)) Ω)) (I : Ideal (is_polynomial_map N K)) => I ∈ 𝓘 ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase_1.IsFunctionField_1 (I.map (MvPolynomial.map (algebraMap K Ω))) x ∧ adjoin Ω (Set.range t) = ⊤ ∧ RingHom.ker (aeval t : _ →ₐ[Ω] R) = P
  have F := (Ideal.span {MvPolynomial.map (algebraMap K Ω) χ}).finite_minimalPrimes_of_isNoetherianRing.image fun P => Classical.epsilon (Q P)
  refine ⟨F.toFinset, fun I m => ?_⟩
  obtain ⟨c0, R, _, _, x, t, f, r, g, z⟩ := h I m
  obtain ⟨m₁, R₁, _, _, x₁, t₁, f₁, g₁, k₁⟩ := Classical.epsilon_spec (p := Q _) ⟨I, m, R, _, _, _, _, f, g, rfl⟩
  obtain ⟨η, w⟩ := symplectic_similitude_product_transport t₁ _ g₁ g k₁
  exact ⟨_, F.mem_toFinset.2 ⟨_, field_membership_of_fixed_points t g r ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K Ω).injective)).2 c0) z, rfl⟩, m₁, R, _, _, _, _, f, ProjectiveVarieties_1.B.DifferentiableFieldMaps.eventually_analytic_orbit_relation f₁ η w⟩
end ProjectiveVarieties_1.D
