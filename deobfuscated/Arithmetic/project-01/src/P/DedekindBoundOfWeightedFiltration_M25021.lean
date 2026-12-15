import P.SharpConductorHypotheses_M17918
import P.AlgebraicIndependentOfAdjoinEqTop_M61791
import P.ExistsBoundedLocalIdealExpansion_M41528
import P.ExistsComputablePhaseBound_M95457
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B Set

theorem dedekind_bound_of_weighted_filtration : SharpConductorHypotheses → WeightedRingFiltration → dedekind_field_bound_4 := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D pro_100 compatible_lift_of_unit_eval exists_valuation_comparison_family m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D pro_100 compatible_lift_of_unit_eval exists_valuation_comparison_family
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 compatible_lift_of_unit_eval.1.1
  have exists_uniform_factorial_threshold : ∀ (f : is_polynomial_map N k) m, homogeneousComponent m f ∈ exists_nsmul_mem_lattice_span (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => compatible_lift_of_unit_eval.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : is_polynomial_map N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ exists_nsmul_mem_lattice_span (gen G) := fun f => (assemble_complex_blocks.exists_bounded_local_ideal_expansion f).trans
    ⟨fun q => (congrArg (· ∈ exists_nsmul_mem_lattice_span (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (exists_uniform_factorial_threshold f m).2 (q m)),
      fun q m => (exists_uniform_factorial_threshold f m).1 (((o.gen N k J G).2.1 (fun _ => d) pro_100.1).2.1 f q m)⟩
  have on : power_series_evaluation_condition (gen G) (algebraMap k R) x := (o.finite_field_condition_10 N d k R J G x pro_100.1 compatible_lift_of_unit_eval).1.1
  have va : ∀ f ∈ exists_nsmul_mem_lattice_span (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := pro_100.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    weierstrass_series_ideal.filtered_piece_le_homogeneous_image (M := fun a => aeval x (row_100 G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((bounded_integral_relation_of_rational.exists_computable_phase_bound o pro_100.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [flat_bound_of_surjective_tests, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := weierstrass_series_ideal.exists_intermediate_field_with_indep_generators (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (weierstrass_series_ideal.exists_quartic_duplication_matrix o.toReductionAndAtlasHypotheses pro_100.2.1 (assemble_complex_blocks.top compatible_lift_of_unit_eval.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine weierstrass_series_ideal.differential_dependence_of_paired_bounds o.exi_138 exists_valuation_comparison_family m0 (fun i => (r₃ m (g i)).2 fun O l c exists_invariant_of_bounded_degree n1 q => ?_) a b
  rw [weierstrass_series_ideal.alg_hom_eq_of_separable_pow n1 e, ← hg i (l, c)]
  exact weierstrass_series_ideal.pow_mul_mem_of_span_mul_le (hh i (l, c)).1 exists_invariant_of_bounded_degree q
end ProjectiveVarieties_1.C
