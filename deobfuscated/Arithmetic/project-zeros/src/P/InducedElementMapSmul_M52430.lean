module

public import P.WeightedChartCondition_M85788
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsFractionOfAdjoinEq_M60767
public import P.EtaleSolutionProductRatio_M96269
public import P.AevalPreservesCongruence_M00706
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace prime_residue_condition_14

variable {p : ℕ} {m : ℕ} {s : fib_100 p m} {i : ℕ}

theorem fraction_eq_swap (hs : is_coordinate_automorphism s i) (l : ℕ) : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq s l = PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 (Equiv.swap 0 i l) := by
  simp only [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, hs l]
  rfl

theorem coordinate_automorphism_equations (hs : is_coordinate_automorphism s i) : s.1 (lie_preservation_equations 0) = lie_preservation_equations i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_coordinate_automorphism (hs : is_coordinate_automorphism s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (fraction_eq_swap hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [fraction_eq_swap hs, Equiv.swap_apply_self]

theorem fiber_irreducible_of_coordinate_map [Fact p.Prime] (hs : is_coordinate_automorphism s i) {N : WeightedIrreducibilityBounds p m} (h : fiber_irreducibility_condition 1 0 N) : fiber_irreducibility_condition 1 i (aeval_preserves_congruence s N) := by
  have exists_full_root_presentation := h.aeval_preserves_congruence s
  rw [mul_one] at exists_full_root_presentation
  unfold fiber_irreducibility_condition at exists_full_root_presentation ⊢
  rw [hyp_coordinate_automorphism hs, fraction_eq_swap hs, Equiv.swap_apply_left] at exists_full_root_presentation
  exact exists_full_root_presentation

variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem induced_element_map_smul (g : fib_100 p m) {M : Fin_101.{0} (padic_matrix_set_transform p)} {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ) (x : Ω.F) :
    induced_element_map h (X.a g • x) = induced_element_map ((X.act.action_measure_preserving g).comp h) x :=
  Mri_100.ext (funext fun _ => rfl)

theorem over_smul_coordinate_map (hs : is_coordinate_automorphism s i) {y : Ω.F} (hy : X.Over {N | fiber_irreducibility_condition 1 0 N} y) :
    X.Over {N | fiber_irreducibility_condition 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [induced_element_map_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← induced_element_map_smul, X.smul_zeta_eq s (fiber_irreducibility_condition.weighted_bound_of_irreducibility hN)]
  exact hn _ (fiber_irreducible_of_coordinate_map hs hN)

end prime_residue_condition_14

open prime_residue_condition_14 in
theorem prime_submodule_residue : prime_residue_condition_14 := by
  intro p _ m Ω κ X Λ s i v j hs height_cons_one_le_sum h_loc_18471 wed_100 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j height_cons_one_le_sum h_loc_18471 wed_100 hj hs
  refine ⟨fix ▸ over_smul_coordinate_map hs (Λ.support_condition v j height_cons_one_le_sum wed_100 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.sym_101 v j height_cons_one_le_sum wed_100 hj)
  simp only [lattice_automorphism_subgroup.smul_metric_cone_box] at law
  rwa [fix, X.smul_zeta_eq s (.inl (homogeneous_base_change_fg (lie_preservation_equations 0) (m + 1 - j))),
    X.smul_zeta_eq s (.inl (Submodule.fg_span_singleton (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m))), congruence_map_fixes_base_change, map_span_eq_span_image, Set.image_singleton,
    coordinate_automorphism_equations hs] at law

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
