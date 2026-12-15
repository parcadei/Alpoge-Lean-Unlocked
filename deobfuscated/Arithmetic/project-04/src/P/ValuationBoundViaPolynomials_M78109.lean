import P.EtaleSolutionProductRatio_M43977
import P.ExistsFiniteTranscendenceBasis_M54753
import P.ExistsIterateStablePrimeSubset_M34353
set_option autoImplicit false

noncomputable section
namespace UniformBounds_1.IntegralFieldExtensions_3
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem valuation_bound_via_polynomials : UniformBounds_1.even_theta_compatibility_of_general_position := by
  intro exists_homogeneous_of_bounded_polynomial _ deg polynomial_bound_of_differential_measure bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := polynomial_bound_of_differential_measure N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, coordinate_values, sum_vanishes_iff_on_uniqueness_sets, ev⟩ := exists_field_model_of_ne_bot (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, mollify_support_and_fderiv, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, exists_valuation_comparison_family, exists_subst_hom_preserving_constant, base_change_morphism, h⟩ := pull exists_homogeneous_of_bounded_polynomial (fun O o => UniformBounds_1.IntermediateFieldBases_1.comap_dvr_or_range_integral O o _) coordinate_values sum_vanishes_iff_on_uniqueness_sets tb mollify_support_and_fderiv
  have quadratic_slice_mem_orbit_cover : ∀ P, aeval coordinate_values P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K exists_valuation_comparison_family.fg σ y E exists_valuation_comparison_family coordinate_values exists_subst_hom_preserving_constant sum_vanishes_iff_on_uniqueness_sets fun θ hθ => opt exists_valuation_comparison_family.tb θ fun n e => hB X cut K coordinate_values quadratic_slice_mem_orbit_cover n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (exists_subst_hom_preserving_constant ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := exists_finite_bihomogeneous_relations ξ W (Regular_1 D m) (hm n m (mm n nN) k W z D exists_iterate_stable_prime_subset gt tb mollify_support_and_fderiv) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ base_change_morphism) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := uniform_points_of_polynomial_relations coordinate_values c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end UniformBounds_1.IntegralFieldExtensions_3
