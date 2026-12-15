module
public import P.TransferPairSumEqCardSmul_M37220
public import P.FiniteFiberMapEqModification_M81457
public import P.NormKroneckerEqMul_M72247
import P.PrimeMeasureConditionIff_M99320
import all P.ExistsFiniteFiberOffExceptionalSet_M11855

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueArithmetic
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis ResidueLinearAlgebra
variable {p : ℕ} [Fact p.Prime]

section Curves_1
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Finset (OnePoint (padic_matrix_set_transform p))} {z z' : OnePoint (padic_matrix_set_transform p) → M.F}

theorem elimination_data_finite_modification {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.HomogeneousEliminationData n n' (z v)) (s) :
    MetricCone.HomogeneousEliminationData n n' (finite_point_modification p N z s) :=
  (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).1 <|
    weighted_condition_finite_modification p N z s hn fun v wed_100 => (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).2 (hk v wed_100)

theorem special_linear_intertwining {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.HomogeneousEliminationData n n' (z v))
    (a : OnePoint (padic_matrix_set_transform p) → ℝ≥0) (s) :
    finite_point_modification p N (fun v => z v ⊞₂ a v • n) s = finite_point_modification p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  finite_modification_add_smul p N z s hn (fun v wed_100 => (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).2 (hk v wed_100)) a

theorem box_cone_finite_modification {P : Set M.F} (hP : BoxCone P) {x : OnePoint (padic_matrix_set_transform p) → M.F}
    {φ : OnePoint (padic_matrix_set_transform p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, PrimePowerFiberScaling P (x v) (φ v))
    {y : M.F} (hy : PrimePowerFiberScaling P y fun u => ∑ v ∈ N, φ v u) (s) :
    finite_point_modification p N (fun v => z v ⊞₂ x v) s = finite_point_modification p N z s ⊞₂ y := by
  classical
  have step : ∀ D ⊆ N, ∃ y', PrimePowerFiberScaling P y' (fun u => ∑ v ∈ D, φ v u) ∧
      finite_point_modification p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = finite_point_modification p N z s ⊞₂ y' := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, PrimePowerFiberScaling.exists_bounded_local_ideal_expansion hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y', hy', e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', hn, par⟩ := (hx a).exists_complement_of_equivariant
      have one := special_linear_intertwining (z := fun v => if v ∈ D then z v ⊞₂ x v else z v) hn
        (fun v wed_100 => par _ (by split_ifs; exacts [hP.box _ (hz v wed_100) _ (hx v).mem, hz v wed_100]))
        (fun v => if v = a then 1 else 0) s
      simp only [Finset.sum_ite_eq', hD (Finset.mem_insert_self a D), ite_true, one_smul] at one
      refine ⟨y' ⊞₂ x a, (hy'.box hP (hx a)).congr fun u _ => by
        rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc hn (elimination_data_finite_modification hn (fun v wed_100 => par _ (hz v wed_100)) s) (par y' hy'.mem),
        ← e, ← one]
      exact finite_point_modification_congr p _ _ _ _ fun v _ => by by_cases wed_100 : v = a <;> simp [wed_100, ha]
  obtain ⟨y', hy', e⟩ := step N subset_rfl
  rw [hy.plane_interpolation_bound hy' fun _ _ => rfl, ← e]
  exact finite_point_modification_congr p _ _ _ _ fun v wed_100 => by simp only [wed_100, ite_true]

theorem linear_relation_space_congr (h : ∀ s ∉ N, finite_point_modification p N z s = finite_point_modification p N z' s) : linear_relation_space p N z = linear_relation_space p N z' := by
  have : Infinite (OnePoint (padic_matrix_set_transform p)) := Infinite.of_injective _ OnePoint.coe_injective
  have independent_sum_matrix_estimate : ∀ {y y' : OnePoint (padic_matrix_set_transform p) → M.F}, (∀ s ∉ N, finite_point_modification p N y s = finite_point_modification p N y' s) →
      matrix_family_bilinear_form (linear_relation_space p N y) (linear_relation_space p N y') = isi_100 (linear_relation_space p N y) ^ 2 := fun {y y'} e => by
    refine tendsto_nhds_unique (weighted_atlas_transform.TranscendentalParameter.tendsto_specialized_pairing _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [N.finite_toSet.compl_mem_cofinite] with s hs
    rw [finite_fiber_map_eq_modification, finite_fiber_map_eq_modification, ← e s hs, pairing_self_eq_norm_sq, ← finite_fiber_map_eq_modification, weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1]
  have e₁ := independent_sum_matrix_estimate h
  have e₂ := independent_sum_matrix_estimate fun s hs => (h s hs).symm
  rw [matrix_family_pairing_comm] at e₂
  refine dist_le_zero.1 (le_of_eq ((pow_eq_zero_iff two_ne_zero).1 ?_))
  rw [dist_sq_eq_symm_integral]
  linarith

theorem real_place_factor_reindex_1 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (padic_matrix_set_transform p) → M.F) (s) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s) = real_place_factor p C (fun v => z (exists_intermediate_field_with_indep_generators p v)) s := by
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 wed_100
  simp only [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective u]

end Curves_1

variable {W : prime_measure_space_2 p} {j : ℕ}

theorem smul_finite_point_modification_1 (σ : residue_coordinate_space) (N) (z : OnePoint (padic_matrix_set_transform p) → W.M.F) (s) :
    σ • finite_point_modification p N z s = finite_point_modification p N (fun v => σ • z v) s :=
  (measure_hom_of_singleton_bounds p N z s (W.act.hom σ) (W.ratio_multiplier_eq σ Unit)).symm

variable [W.IsDense] {g : fib_100 p j} {β : OnePoint (padic_matrix_set_transform p) → ℕ →₀ ℝ} {z : OnePoint (padic_matrix_set_transform p) → W.M.F}

theorem fiber_weight_finite_modification_1 {d : ℕ} {N : Finset (OnePoint (padic_matrix_set_transform p))} (hz : ∀ v ∈ N, fiber_weight_condition d g (β v) (z v))
    (s) : fiber_weight_condition d g (∑ v ∈ N, β v) (finite_point_modification p N z s) := by
  obtain ⟨I, on, hI⟩ := exists_common_variable_support fun v wed_100 => (hz v wed_100).1
  have hz' := fun v wed_100 => prime_measure_condition_iff.1 (hz v wed_100)
  refine prime_measure_condition_iff.2 ⟨⟨I, fun σ I' hσ analytic_comparison_of_trace => ?_, hI⟩,
    elimination_data_finite_modification (finite_coordinate_compatible_pair _) (fun v wed_100 => (hz' v wed_100).2.1) s, fun σ hσ => ?_⟩
  · rw [smul_finite_point_modification_1]
    exact finite_point_modification_congr p _ _ _ _ fun v wed_100 => on v wed_100 σ I' hσ analytic_comparison_of_trace
  ·
    have out := box_cone_finite_modification (s := s) box_cone_of_prime_family (fun v wed_100 => mem_reindexed_fiber_of_avoidance (on v wed_100) hI g)
      (fun v => prime_power_scaling_reindex scale_embedding g (β v)) (fiber_generator_pairing_bound scale_embedding g N β)
    rw [← out, smul_finite_point_modification_1]
    exact finite_point_modification_congr p _ _ _ _ fun v wed_100 => (hz' v wed_100).2.2 σ hσ

variable {D : CommonMeasureFamily W} {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG

theorem fiber_weight_finite_modification {N : Finset (OnePoint (padic_matrix_set_transform p))} (hz : ∀ v ∈ N, fiber_weight_condition_1 G g (β v) (z v)) (s) :
    fiber_weight_condition_1 G g (∑ v ∈ N, β v) (finite_point_modification p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_generated_and_support g (∑ v ∈ N, β v)] with d a b
  have prec := fiber_weight_finite_modification_1 (fun v wed_100 => (a v wed_100).1) s
  refine ⟨prec, le_antisymm (weighted_bilinear_form_bound h hG b.1 b.2 prec) ?_⟩
  rw [pairing_reindexed_weight h hG b.1, ← Finset.sum_congr rfl fun v wed_100 => (a v wed_100).2]
  simpa only [matrix_family_pairing_comm (lifting_coefficient_condition G d)] using sum_pairing_le_modified_pairing p N z s (lifting_coefficient_condition G d)

theorem finite_modification_map (O : PrimeLinearModel D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), fiber_weight_condition_1 G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.transfer_invariant_valuation_predicate (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s)) =
      finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => O.transfer_invariant_valuation_predicate (z v)) (exists_intermediate_field_with_indep_generators p s) := by
  rw [real_place_factor_reindex_1, real_place_factor_reindex_1]
  exact transfer_pair_sum_eq_card_smul h hG O.T C (β := fun v => β (exists_intermediate_field_with_indep_generators p v))
    (fun v wed_100 => hz _ (Finset.mem_map_of_mem _ wed_100)) s

theorem finite_modification_reindex (O : PrimeLinearModel D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), fiber_weight_condition_1 G g (β v) (z v)) {s} (hs : s ∉ C.map (exists_intermediate_field_with_indep_generators p)) :
    O.transfer_invariant_valuation_predicate (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z s) = finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => O.transfer_invariant_valuation_predicate (z v)) s := by
  refine adjoint_finite_point_modification p _ z O.T.transfer_invariant_valuation_predicate (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  have signed_prime_index := finite_modification_map h hG O hz OnePoint.infty
  rw [finite_modification_basepoint_independent p _ _ s (exists_intermediate_field_with_indep_generators p OnePoint.infty), ← signed_prime_index, O.T.transfer_invariant_valuation_predicate.integral_test_invariant_2,
    finite_modification_basepoint_independent p _ _ (exists_intermediate_field_with_indep_generators p OnePoint.infty) s]

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueArithmetic
