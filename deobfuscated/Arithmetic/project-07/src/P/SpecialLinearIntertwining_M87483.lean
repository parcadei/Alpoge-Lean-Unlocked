module
public import P.TransferPairSumEqCardSmul_M69044
public import P.FiniteFiberMapEqModification_M81457
public import P.NormKroneckerEqMul_M72247
import P.PrimeMeasureConditionIff_M57842
import all P.ExistsFiniteFiberOffExceptionalSet_M81284

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueArithmetic
open MetricCone Had_100 PrimeLocalAnalysis ResidueLinearAlgebra
variable {p : ℕ} [Fact p.Prime]

section Curves_1
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Finset (OnePoint (padic_matrix_set_transform p))} {z z' : OnePoint (padic_matrix_set_transform p) → M.F}

theorem elimination_data_finite_modification {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.HomogeneousEliminationData n n' (z v)) (s) :
    MetricCone.HomogeneousEliminationData n n' (finite_point_modification p N z s) :=
  (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).1 (weighted_condition_finite_modification p N z s hn fun v wed_100 => (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).2 (hk v wed_100))

theorem special_linear_intertwining {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, MetricCone.HomogeneousEliminationData n n' (z v))
    (a : OnePoint (padic_matrix_set_transform p) → ℝ≥0) (s) :
    finite_point_modification p N (fun v => z v ⊞₂ a v • n) s = finite_point_modification p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  finite_modification_add_smul p N z s hn (fun v wed_100 => (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).2 (hk v wed_100)) a

theorem box_cone_finite_modification {P : Set M.F} (hP : BoxCone P) {x : OnePoint (padic_matrix_set_transform p) → M.F}
    {φ : OnePoint (padic_matrix_set_transform p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, PrimePowerFiberScaling P (x v) (φ v)) {y : M.F}
    (hy : PrimePowerFiberScaling P y fun u => ∑ v ∈ N, φ v u) (s) : finite_point_modification p N (fun v => z v ⊞₂ x v) s = finite_point_modification p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, PrimePowerFiberScaling P y (fun u => ∑ v ∈ D, φ v u) ∧
      finite_point_modification p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = finite_point_modification p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, PrimePowerFiberScaling.exists_bounded_local_ideal_expansion hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', adj_100, par⟩ := (hx a).exists_complement_of_equivariant
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v wed_100 => by
        split_ifs
        exacts [hP.box _ (hz v wed_100) _ (hx v).mem, hz v wed_100]
      have one := special_linear_intertwining adj_100 (fun v wed_100 => par _ (mem v wed_100)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 (elimination_data_finite_modification adj_100 (fun v wed_100 => par _ (hz v wed_100)) s) (par y hy.mem), ← e, ← one]
      refine finite_point_modification_congr p _ _ _ _ fun v _ => ?_
      by_cases wed_100 : v = a
      · simp [wed_100, ha]
      · simp [wed_100]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.plane_interpolation_bound hy' fun _ _ => rfl, ← e]
  exact finite_point_modification_congr p _ _ _ _ fun v wed_100 => (ite_eq_left wed_100).symm

theorem linear_relation_space_congr (h : ∀ s ∉ N, finite_point_modification p N z s = finite_point_modification p N z' s) : linear_relation_space p N z = linear_relation_space p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, isi_100 (finite_point_modification p N z s) = r) → matrix_family_bilinear_form (linear_relation_space p N z) (linear_relation_space p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((linear_relation_space p N z).tendsto_specialized_pairing (linear_relation_space p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [finite_fiber_map_eq_modification, ← h s hs, pairing_self_eq_norm_sq, hr s hs]))
  have left := prod _ fun s _ => (finite_modification_invariant p N z s).symm
  have right := prod _ fun s hs => (congrArg isi_100 (h s hs)).trans (finite_modification_invariant p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [dist_sq_eq_symm_integral]
  linarith

theorem real_place_factor_reindex_1 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (padic_matrix_set_transform p) → M.F) (s) :
    finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s) = real_place_factor p C (fun v => z (exists_intermediate_field_with_indep_generators p v)) s :=
  finite_point_modification_congr p _ _ _ _ fun v wed_100 => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 wed_100
    rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]
end Curves_1

variable {W : prime_measure_space_2 p} {j : ℕ}

theorem smul_finite_point_modification_1 (σ : residue_coordinate_space) (N) (z : OnePoint (padic_matrix_set_transform p) → W.M.F) (s) :
    σ • finite_point_modification p N z s = finite_point_modification p N (fun v => σ • z v) s :=
  (measure_hom_of_singleton_bounds p _ _ _ (W.act.hom σ) (W.ratio_multiplier_eq σ Unit)).symm

variable [W.IsDense] {g : fib_100 p j} {β : OnePoint (padic_matrix_set_transform p) → ℕ →₀ ℝ} {z : OnePoint (padic_matrix_set_transform p) → W.M.F}

theorem fiber_weight_finite_modification_1 {d : ℕ} {N : Finset (OnePoint (padic_matrix_set_transform p))} (hz : ∀ v ∈ N, fiber_weight_condition d g (β v) (z v)) (s) :
    fiber_weight_condition d g (∑ v ∈ N, β v) (finite_point_modification p N z s) := by
  obtain ⟨I, on, hI⟩ := exists_common_variable_support fun v wed_100 => (hz v wed_100).1
  refine prime_measure_condition_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    elimination_data_finite_modification (finite_coordinate_compatible_pair _) (fun v wed_100 => (prime_measure_condition_iff.1 (hz v wed_100)).2.1) s, fun σ hσ => ?_⟩
  · rw [smul_finite_point_modification_1]
    exact finite_point_modification_congr p _ _ _ _ fun v wed_100 => on v wed_100 a I' ha hd
  · rw [← box_cone_finite_modification box_cone_of_prime_family (fun v wed_100 => mem_reindexed_fiber_of_avoidance (on v wed_100) hI g) (fun v => prime_power_scaling_reindex scale_embedding g (β v))
      (fiber_generator_pairing_bound scale_embedding g N β), smul_finite_point_modification_1]
    exact finite_point_modification_congr p _ _ _ _ fun v wed_100 => (prime_measure_condition_iff.1 (hz v wed_100)).2.2 σ hσ

variable {D : CommonMeasureFamily W} {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG

theorem fiber_weight_finite_modification {N : Finset (OnePoint (padic_matrix_set_transform p))} (hz : ∀ v ∈ N, fiber_weight_condition_1 G g (β v) (z v)) (s) :
    fiber_weight_condition_1 G g (∑ v ∈ N, β v) (finite_point_modification p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_generated_and_support g (∑ v ∈ N, β v)] with d a b
  have prec := fiber_weight_finite_modification_1 (fun v wed_100 => (a v wed_100).1) s
  refine ⟨prec, le_antisymm (weighted_bilinear_form_bound h hG b.1 b.2 prec) ?_⟩
  rw [pairing_reindexed_weight h hG b.1, ← Finset.sum_congr rfl fun v wed_100 => (a v wed_100).2, matrix_family_pairing_comm]
  simpa only [matrix_family_pairing_comm (lifting_coefficient_condition G d)] using sum_pairing_le_modified_pairing p N z s (lifting_coefficient_condition G d)

theorem finite_modification_map (O : PrimeLinearModel D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), fiber_weight_condition_1 G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.transfer_invariant_valuation_predicate (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s)) = finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => O.transfer_invariant_valuation_predicate (z v)) (exists_intermediate_field_with_indep_generators p s) := by
  rw [real_place_factor_reindex_1, real_place_factor_reindex_1]
  exact transfer_pair_sum_eq_card_smul h hG O.T C (fun v wed_100 => hz _ (Finset.mem_map_of_mem _ wed_100)) s

theorem finite_modification_reindex (O : PrimeLinearModel D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), fiber_weight_condition_1 G g (β v) (z v)) {s} (hs : s ∉ C.map (exists_intermediate_field_with_indep_generators p)) :
    O.transfer_invariant_valuation_predicate (finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) z s) = finite_point_modification p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => O.transfer_invariant_valuation_predicate (z v)) s := by
  refine adjoint_finite_point_modification p _ z O.T.transfer_invariant_valuation_predicate (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [finite_modification_basepoint_independent p _ _ s (exists_intermediate_field_with_indep_generators p OnePoint.infty), finite_modification_basepoint_independent p _ z s (exists_intermediate_field_with_indep_generators p OnePoint.infty),
    ← finite_modification_map h hG O hz, O.transfer_preserves_size]

end Ari_102.Pri_101.PrimeResidueArithmetic
