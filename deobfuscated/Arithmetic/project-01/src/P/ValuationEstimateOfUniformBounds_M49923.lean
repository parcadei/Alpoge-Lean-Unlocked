import P.ExistsBoundedConjugateCocharacter_M36762
import P.ExistsValuationComparisonFamily_M97671
import P.PeriodIsogenyData_M86353
import P.ExistsRightInverseMinorBound_M83449
set_option autoImplicit false
noncomputable section
namespace root_coordinate_subspace.PolynomialValuations_1
open Set ValuedFieldExtensions_6 UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
theorem valuation_estimate_of_uniform_bounds (root_coordinate_subspace_condition : root_coordinate_subspace.etale_solution_of_paired_bounds) (uniform_valuation_bound_of_dehomogenization : UniformBounds_1.local_monomial_factorization_condition) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (exists_finite_valuation_cover_2 : root_coordinate_subspace.ultrafilter_weight_splitting_principle) : root_coordinate_subspace.valuation_units_for_representation_family := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g exists_congruent_lift_of_small_coordinates kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (uniform_polynomial_criterion J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (eval_coordinate_pair D u ^ m) := fun O o => by
    by_cases symmetric_shear_conjugation : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [symmetric_shear_conjugation, map_zero]; exact zero_le⟩
    by_cases off : uniform_polynomial_criterion J O.valuation x
    · obtain ⟨j, wei_130, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((intermediate_valuation_condition_holds_4 Ω R co.1 _ z D co.exists_valuation_comparison_family _ m _).2.2 g exists_congruent_lift_of_small_coordinates).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : uniform_polynomial_criterion J V.valuation x := ⟨j, wei_130, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, quotient_valuation_subring, b⟩ := root_coordinate_subspace_condition Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, mixed_anticommutator_eq_scaled_delta, y2⟩ := ValuedPolynomialExtension.exists_unit_coords_same_valuation (D := D) quotient_valuation_subring fun e => symmetric_shear_conjugation (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => mixed_anticommutator_eq_scaled_delta, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, eva_101, -, q⟩ := uniform_valuation_bound_of_dehomogenization Ω R co.1 _ z D co.exists_valuation_comparison_family m m0 g symmetric_shear_conjugation kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => symmetric_shear_conjugation (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, ValuedPolynomialExtension.symmetric_lift_of_box fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => eva_101 j))
  obtain ⟨U, T, H⟩ := UltraproductTransport.exists_ring_model_of_galois_rat_func (Ω := Ω) exists_finite_valuation_cover_2 J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => eval_coordinate_pair D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, lattice_span_locus_mono, a, c, c1, -, b⟩ := H O
  refine ⟨u, lattice_span_locus_mono, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact one_le_height _ _
  · exact log_height_le_of_comparison (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end root_coordinate_subspace.PolynomialValuations_1
