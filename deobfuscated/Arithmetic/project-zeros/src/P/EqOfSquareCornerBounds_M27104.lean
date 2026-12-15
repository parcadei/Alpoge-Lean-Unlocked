module

public import P.WeightedChartCondition_M85788
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.CompareLocalMeasureProfiles_M75316
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.AevalPreservesCongruence_M00706
public import P.SquareCornerBounds_M94311

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily)

namespace prime_residue_bound

theorem eq_of_square_corner_bounds {L : Type} [CompleteValuedLattice L] {x y : Mri_100 L} (h : SquareCornerBounds x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end prime_residue_bound

theorem prime_residue_bound_holds_1 : prime_residue_bound := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk the_104 h
  obtain ⟨o₁, sum_eq_zero_1, -, h_loc_3098, h_arg_2449⟩ := S.exists_compatible_filtration_pair (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, pair_compatible, -, h_loc_11235, -⟩ := S.exists_compatible_filtration_pair (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) j) = S.G (recursive_weight_bound U) (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    fun j hj => (S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _)).trans (S.gluing_component_eq_comparison ok.pf weighted_integer_admissible hj)
  have h_le_3056 : ∀ j ≤ m + 1, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.G (recursive_weight_bound U) (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
    intro j hj
    have := ((S.equivariant_filtration_of_le ok.pf hj).eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization (ι := ι) (l := i))).on lie_equations_valuation_comparison.ge
    simpa [PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition, PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices] using this
  have top : S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = S.G (recursive_weight_bound U) (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    (congrArg _ (gluing_at_succ _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : Sig_100 W.M := ⟨_, o₁, sum_eq_zero_1⟩
  let n₂ : Sig_100 W.M := ⟨_, o₂, pair_compatible⟩
  obtain ⟨x₁, y₁⟩ := the_104 n₁ (h_le_3056 _ le_rfl) h_loc_3098
  obtain ⟨x₂, y₂⟩ := the_104 n₂ (h_le_3056 _ hk) h_loc_11235
  have base : SquareCornerBounds (x ⊞₂ S.G (recursive_weight_bound U) (m + 1) k (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ S.G (recursive_weight_bound U) (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations i)))
      (y ⊞₂ S.G (recursive_weight_bound U) (m + 1) k (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ S.G (recursive_weight_bound U) (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations i))) 0 := by
    rw [h]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  have singleton_le_lift_box := SquareCornerBounds.presentation_support_restriction sum_eq_zero_1 (sum_eq_zero_1.weighted_matrix_condition_add_2 x₁ (h_arg_2449 k hk)) (sum_eq_zero_1.weighted_matrix_condition_add_2 y₁ (h_arg_2449 k hk)) base
  exact prime_residue_bound.eq_of_square_corner_bounds (singleton_le_lift_box.presentation_support_restriction pair_compatible x₂ y₂)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
