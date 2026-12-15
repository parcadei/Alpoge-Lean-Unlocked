module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.MatrixFamilyPairingComm_M10674
public import P.AevalPreservesCongruence_M00706
public import P.ExistsFractionOfAdjoinEq_M60767
public import P.EtaleSolutionProductRatio_M96269
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace prime_subset_condition

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem fiber_action_smul (g : fib_100 p m) (c : witt_vector_ring p) (v : prime_residue_space_3 p) : fiber_action g (c • v) = c • fiber_action g v := by
  unfold fiber_action
  rw [Finsupp.sum_smul_index (h := fun l x => x • assemble_polynomial_family (g.1 (lie_preservation_equations l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem zero_lie_base_change_invariant (g : fib_100 p m) (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (k : ℕ) : aeval_preserves_congruence g (homogeneous_gluing_base_change (lie_preservation_equations 0) k) = homogeneous_gluing_base_change (lie_preservation_equations 0) k := by
  rw [congruence_map_fixes_base_change, hg]

theorem zero_lie_chart_invariant (g : fib_100 p m) (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) = map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) := by
  rw [map_aeval_eq_zero_of_ker_le, map_span_eq_span_image, Set.image_singleton, hg]

theorem fiber_irreducibility_preserved {g : fib_100 p m} (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hh : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) {N : WeightedIrreducibilityBounds p m}
    (h : fiber_irreducibility_condition 1 0 N) : fiber_irreducibility_condition 1 0 (aeval_preserves_congruence g N) := by
  have exists_full_root_presentation := h.aeval_preserves_congruence g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← congruence_hyp, hh]
  unfold fiber_irreducibility_condition at exists_full_root_presentation ⊢
  rw [hyp_eq] at exists_full_root_presentation
  simp only [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, mul_one, hg] at exists_full_root_presentation
  exact exists_full_root_presentation

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem induced_element_map_smul (g : fib_100 p m) {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ) (x : Ω.F) :
    induced_element_map h (X.a g • x) = induced_element_map ((X.act.action_measure_preserving g).comp h) x :=
  Mri_100.ext (funext fun _ => rfl)

theorem action_preserves_irreducible_locus {g : fib_100 p m} (hg : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0) (hh : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | fiber_irreducibility_condition 1 0 N} y) : X.Over {N | fiber_irreducibility_condition 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [induced_element_map_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← induced_element_map_smul, X.smul_zeta_eq g (fiber_irreducibility_condition.weighted_bound_of_irreducibility hN)]
  exact hn _ (fiber_irreducibility_preserved hg hh hN)

end prime_subset_condition

open prime_subset_condition in
theorem prime_subset_condition_holds : prime_subset_condition := by
  intro p _ m Ω κ X O g v j y wed_100 hg hh hy
  obtain ⟨support_condition, law⟩ := hy
  refine ⟨action_preserves_irreducible_locus hg hh support_condition, ?_⟩
  have off : ((p : witt_vector_ring p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, wed_100, _root_.smul_zero]
  have homogeneous_frobenius_lift := X.smul_zeta_eq g (.inl (homogeneous_base_change_fg (lie_preservation_equations 0) (m + 1 - j)))
  have bounded_complexity_polynomial_locus := X.smul_zeta_eq g (.inl (Submodule.fg_span_singleton (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)))
  rw [zero_lie_base_change_invariant g hg] at homogeneous_frobenius_lift
  rw [zero_lie_chart_invariant g hg] at bounded_complexity_polynomial_locus
  rw [← fiber_action_smul, ← O.move g _ off hg hh, ← homogeneous_frobenius_lift, ← bounded_complexity_polynomial_locus, ← lattice_automorphism_subgroup.smul_metric_cone_box, ← lattice_automorphism_subgroup.smul_metric_cone_box, ← lattice_automorphism_subgroup.smul_metric_cone_box, law]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
