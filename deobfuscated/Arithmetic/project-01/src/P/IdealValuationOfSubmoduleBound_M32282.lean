import P.BihomogeneousAtlasHypotheses_M32477
import P.AevalPreservesCongruence_M66281
import P.IsIntegralOfPrimeLocalTests_M49583

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.B ProjectiveVarieties_1.B.ProjectiveFinitePlaces

namespace ProjectiveVarieties_1.D

theorem weierstrass_series_ideal.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (is_polynomial_map N K)} {G : J → is_polynomial_map N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : polynomial_ideal_family_condition D I (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := ProjectiveVarieties_1.E.ProjectiveHeightPolynomials.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem ideal_valuation_of_submodule_bound : DedekindValuationHypotheses → specialization_valuation_extension_condition → valuation_elimination_condition → uniform_moved_ideal_presentation := by
  intro o exists_injective_matrix_extension ⟨HasBoundedRelationComplexity, _, pow_100⟩ N n d
  have k := o.toReductionAndAtlasHypotheses.toRadicalModuleHypotheses.toRadicalIdealCriteria
  obtain ⟨cartan_type_d_apply, pow_100⟩ := pow_100 (N + d)
  generalize HasBoundedRelationComplexity (N + d) = D at cartan_type_d_apply pow_100
  refine ⟨D, (bounded_family_indices N D).card, fun K _ _ T I ⟨cont_diff_at_smul_fderiv_apply, cut, gt, red⟩ => ?_⟩
  have m₀ : IntegralProjectiveFamily n d 0 0 I := ⟨cut, cont_diff_at_smul_fderiv_apply.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (cont_diff_at_smul_fderiv_apply.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.exists_bihomogeneous_coordinates N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans cartan_type_d_apply)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := recover_ideal_from_homogeneous_generators k o.local_ratio_and_ne_zero ((k.ideal_field_of_smooth_hypersurface N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => frobenius_semilinear_generation ((h f).2 p)
    obtain ⟨R, _, _, x, compatible_lift_of_unit_eval, total_degree_aeval_le_sq, ge⟩ := o.finite_prime_condition_9 N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, compatible_lift_of_unit_eval, total_degree_aeval_le_sq, ge, gt R _ (admissible_weight_valuation_bound_1 k e compatible_lift_of_unit_eval)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (exists_injective_matrix_extension N D K O (move g I)).1
    exact ⟨g, _, weierstrass_series_ideal.up e, G, rfl, (pow_100 N n d 0 0 K O _ le_rfl ((k.ideal_field_of_smooth_hypersurface N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end ProjectiveVarieties_1.D
