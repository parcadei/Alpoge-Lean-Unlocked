import P.ExistsFilteredSectionPair_M79571
import P.EqValuationInteger_M92739
import P.MinpolyCoeffMemAdjoin_M10527

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : ResidueFieldSpecialization F K g)

theorem ResidueFieldSpecialization.is_integral_iff_mem_add_closure (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.mem_of_integral_fraction h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.transcendental_and_finite_dimensional_1.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.mem_adjoin_of_compatible_algebra_maps
      (minpoly_coeff_mem_adjoin D.transcendental_and_finite_dimensional_1.1 h i) (D.minpoly_coeff_mem_approx_ring hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem ResidueFieldSpecialization.reduced_algebra_integrality :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.transcendental_and_finite_dimensional_1.2
  have := is_discrete_valuation_ring fun a => (D.mem a).1
  have := fraction_ring_of_integers fun a => (D.mem a).1
  finite_integral_closure_adjoin D.transcendental_and_finite_dimensional_1.1 D.O

theorem polynomial_property_of_differentiability : Regular_1 := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.valuation_specialization_of_injective
  refine ⟨finite_field_of_surjective_map (fun a => (D.mem a).1) τ hτ, D.residue_zero_iff_valuation_small, D.exists_uniform_flat_bound, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.reduced_algebra_integrality, D.is_integral_iff_mem_add_closure⟩, ⟨D.swap.reduced_algebra_integrality, D.swap.is_integral_iff_mem_add_closure⟩]

end w_arith.PolynomialLinearAlgebra_1.Field
