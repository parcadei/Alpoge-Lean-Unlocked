module

public import P.SignedLevelRealization_M88912
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.ExistsValuationComparisonFamily_M93186
public import P.EtaleSolutionProductRatio_M96269
public import P.AevalPreservesCongruence_M00706
public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace signed_level_prime_congruence_condition_1

theorem weighted_matrix_condition_finset_sum {K : Type} [Field K] {M : Fin_101.{0} K} (N : Sig_100 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.weighted_witt_matrix_condition (u α)) : N.weighted_witt_matrix_condition (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.weighted_witt_matrix_condition (u α)) → N.weighted_witt_matrix_condition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.adj_100.weighted_matrix_condition_smul_2 N.adj_100.weighted_matrix_condition_self 0
    | cons a l ih =>
      intro hl
      exact N.adj_100.weighted_matrix_condition_add_2 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem gluing_equations_apply {p m : ℕ} (a c : ℕ) (i : ℕ) :
    finsupp_integer_weight_compatibility (Finsupp.single a 1) (homogeneous_gluing_base_change (lie_preservation_equations c : weighted_polynomial_submodule_of_lattice_pairs p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => homogeneous_gluing_base_change (lie_preservation_equations c : weighted_polynomial_submodule_of_lattice_pairs p m) i ⊓ weighted_bounds_of_coefficients p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Dg : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
include ok

private theorem smul_glued_coordinate {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) = S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

end signed_level_prime_congruence_condition_1

open signed_level_prime_congruence_condition_1 in
theorem prime_congruence_property : signed_level_prime_congruence_condition_1 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_loc_25116 a
  refine weighted_matrix_condition_finset_sum _ _ _ fun k _ => weighted_matrix_condition_finset_sum _ _ _ fun j _ => (signed_level_realization R h g (split_two_indices A l)).adj_100.weighted_matrix_condition_smul_2 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (recursive_weight_bound U) (m + 1) ((j : ℕ) + 1) (Z k) = Fin_101.map_mem_cone_of_maps_generators _ ((R.hφ.comp (W.ratio_multiplier_eq h)) Unit)
      (R.X.act.adjoint_sub_eq_smul_imaginary_unit g (R.X.ζ (homogeneous_gluing_base_change (lie_preservation_equations (split_two_indices A k)) ((j : ℕ) + 1)))) := by
    rw [← h_loc_25116 k, ← smul_glued_coordinate S ok _ h (local_fraction_spec g _) hj, ← R.val _ (.inl (homogeneous_base_change_fg _ _)),
      R.X.modular_action_equivariance g _ (.inl (homogeneous_base_change_fg _ _)), congruence_map_fixes_base_change]
    rfl
  rw [e]
  refine (PrimeLocalAnalysis.map_weighted_matrix_condition _ _).2 ((PrimeLocalAnalysis.map_weighted_matrix_condition _ _).2 ?_)
  exact R.X.weighted_matrix_condition_of_integer_weight (.inl (homogeneous_base_change_fg _ _)) (gluing_equations_apply _ _ _)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
