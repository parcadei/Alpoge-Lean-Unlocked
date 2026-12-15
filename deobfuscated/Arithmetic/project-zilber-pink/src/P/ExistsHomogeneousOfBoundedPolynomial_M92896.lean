module

public import P.FlatConditionTranspose_M32892

public import P.NormKroneckerEqMul_M72247

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (Is local_orbit_comparison move exi_106 power_series_evaluation_conditions top)
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (residue_reindex_of_coordinate_agreement moved_locus_eq_smul exists_complex_lattice_realization)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (finite_coordinate_projection_depends_on depends_on_reindexed_set)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
export _root_.Ari_102.PrimeLocalAnalysis.BoxCone (prime_power_fiber_scaling_finset_sum)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (PrimePowerFiberScaling finset_sum_character_congr_1 supported_box_cone_and_closed factorial_exp_bound_spec filtration_pair_compatible_of_finite ker_reindex_eq_move)
export _root_.Ari_102.PrimeLocalAnalysis (finite_coordinate_union residue_smul_comm valuation_projection_union joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimePowerFiberScaling
export _root_.Ari_102.PrimeLocalAnalysis.PrimePowerFiberScaling (box prime_power_fiber_scaling_finset_sum norm_kronecker_eq_mul smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimePowerFiberScaling
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
export _root_.Ari_102.PrimeLocalAnalysis.supported_on_variables (mono)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.supported_on_variables
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (prime_power_lift_condition_reindex)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : fib_100 p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem effective_bound_of_prime_power_window (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev exists_homogeneous_of_bounded_polynomial (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)

private theorem adjoint_representation_compatibility (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) :
    exists_homogeneous_of_bounded_polynomial ι g l = prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g) (exists_geometric_bound_of_generators _ (ι l)) :=
  (reindex_embedded_generator (effective_bound_of_prime_power_window p j) ι g l).symm

private theorem coordinate_eq_iff (m : ℕ) (ω ω' : characteristic_locus) :
    exists_geometric_bound_of_generators (p ^ (j + 1)) m ω = exists_geometric_bound_of_generators _ m ω' ↔ ω (sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) m) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq _ m) := by
  have lt : ∀ ω : characteristic_locus, (ω (sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (effective_bound_of_prime_power_window p j))
  rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem sum_depends_on_image (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => exists_geometric_bound_of_generators q (ι l) ω) ↑(s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem siegel_uniformization_torsion_orbit_sum (ι : ℕ ↪ ℕ) (g : fib_100 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    siegel_uniformization_1 fun ω α => exists_homogeneous_of_bounded_polynomial ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := siegel_uniformization_1.prime_power_lift_condition_reindex (uniformization_row_sum (effective_bound_of_prime_power_window p j) (i.trans ι)) (lie_representation_of_adjoint_generation _ ι g)
  convert h using 1; funext ω α; exact congrFun (adjoint_representation_compatibility ι g (i α)) ω

theorem uniformization_orbit_matrix (ι : ℕ ↪ ℕ) (g : fib_100 p j) (s : Finset ℕ) : siegel_uniformization_1 fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω :=
  siegel_uniformization_torsion_orbit_sum ι g (Function.Embedding.subtype _)

theorem uniformization_of_reindexed_orbit (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : siegel_uniformization_1 (exists_homogeneous_of_bounded_polynomial ι g l) :=
  (joint_iff_marginals_and_independence.1 (siegel_uniformization_torsion_orbit_sum ι g (Function.Embedding.punit l))).1 ()

theorem reindexed_orbit_condition (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : (fiber_nilpotent_generators_1 ι g l).Is (exists_homogeneous_of_bounded_polynomial ι g l) := by
  have h := factorial_exp_bound_spec (effective_bound_of_prime_power_window p j) (ι l)
  unfold FilteredNilpotentGenerators.Is at h ⊢; rw [adjoint_representation_compatibility, ker_reindex_eq_move, h]; rfl

theorem orbit_matrix_mul (g' : fib_100 p j) (l : ℕ) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g') (exists_homogeneous_of_bounded_polynomial ι g l) = exists_homogeneous_of_bounded_polynomial ι (g' * g) l :=
  residue_coordinate_equivariance ι (effective_bound_of_prime_power_window p j) g' _

theorem orbit_matrix_reindex (ι : ℕ ↪ ℕ) (g : fib_100 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω) fun ω (l : t) => exists_homogeneous_of_bounded_polynomial ι g l ω := by
  have key := Indep.prime_power_lift_condition_reindex (indep_of_disjoint_supports (sum_depends_on_image (p ^ (j + 1)) ι s)
    (sum_depends_on_image (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (factorial_exp_bound_inj.1 e)).2 h))
    (lie_representation_of_adjoint_generation _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (adjoint_representation_compatibility ι g l) ω

theorem fiber_action_fixes {I : Finset prime_measure_index} {z : W.M.F} (h : supported_on_variables I z)
    (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) ∉ I) (g : fib_100 p j) : lie_representation_of_adjoint_generation _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  refine h _ _ (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem power_series_supported_on_prime_indices (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (fiber_nilpotent_generators_1 ι g l).power_series_evaluation_condition z) :
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) ι d) z := by
  have h1 := supported_on_variables.mono (I := {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)}) (y := (lie_representation_of_adjoint_generation _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (mem_index_set_iff.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using supported_on_variables.renaming h1 (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hg)

def reindexed_fiber_set (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) (g : fib_100 p j) : Set W.M.F :=
  {z | ∀ l, MetricCone.HomogeneousEliminationData ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) z}

theorem box_cone_of_prime_family : BoxCone (reindexed_fiber_set W ι g) := by
  have o l := FilteredNilpotentGenerators.adj_100 (W := W) (fiber_nilpotent_generators_1 ι g l)
  refine ⟨fun l => by simp [MetricCone.HomogeneousEliminationData, MetricCone.bilinear_form_zero_left], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).weighted_condition_iff_elimination.1 ((o l).weighted_matrix_condition_smul_2 ((o l).weighted_condition_iff_elimination.2 (hz l)) c)
  · exact (o l).weighted_condition_iff_elimination.1
      ((o l).weighted_matrix_condition_add_2 ((o l).weighted_condition_iff_elimination.2 (hx l)) ((o l).weighted_condition_iff_elimination.2 (hy l)))

private theorem renaming_fixes_coordinate_element_1 {a : residue_coordinate_space} {I : Finset prime_measure_index} (h : Renaming a.1 I) :
    a • finite_coordinate_element W I = finite_coordinate_element W I :=
  (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨a, I⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices I) h.move_prefix_image.2).trans (one_smul _ _)

theorem finite_coordinate_fixed {a : residue_coordinate_space} {I : Finset prime_measure_index} (h : Renaming a.1 I) :
    a • witt_lift_matrix_condition W (fin_110 I) = witt_lift_matrix_condition W (fin_110 I) ∧ a • finite_coordinate_element W I = finite_coordinate_element W I := by
  refine ⟨?_, renaming_fixes_coordinate_element_1 h⟩
  rw [smul_local_observable a ⟨I, FiniteMeasureModels.finite_coordinate_projection_depends_on I⟩]
  refine valuation_matrix_eq_of_same_fibers (fun _ _ e => (FiniteMeasureModels.depends_on_reindexed_set h (FiniteMeasureModels.finite_coordinate_projection_depends_on I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm characteristic_locus).symm ω) ((↑a : Equiv.Perm characteristic_locus).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem smul_pair_norm (a : residue_coordinate_space) (n n' : W.M.F) (b : ℝ) : a • norm_kronecker_eq_mul n n' b = norm_kronecker_eq_mul (a • n) (a • n') b := by
  unfold norm_kronecker_eq_mul; rw [smul_box_add, residue_smul_comm, residue_smul_comm]

theorem group_action_on_reindexed_element (g' : fib_100 p j) : lie_representation_of_adjoint_generation _ ι g' • reindexed_weighted_element W ι g β = reindexed_weighted_element W ι (g' * g) β := by
  unfold reindexed_weighted_element; rw [smul_finset_sum_character_1]; refine finset_sum_character_congr_1 fun l _ => ?_
  have hB : fiber_nilpotent_generators_1 ι (g' * g) l = FilteredNilpotentGenerators.move (lie_representation_of_adjoint_generation (p ^ (j + 1)) ι g') (fiber_nilpotent_generators_1 ι g l) := by
    simp [fiber_nilpotent_generators_1, FilteredNilpotentGenerators.move, map_mul]
  rw [hB, (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).1, (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).2, smul_pair_norm]

theorem reindexed_weighted_variables (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) :
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) ι d) (reindexed_weighted_element W ι g β) := by
  have hc := (supported_box_cone_and_closed (X := W.M.F) (prime_measure_indices (p ^ (j + 1)) ι d)).1
  unfold reindexed_weighted_element; refine BoxCone.prime_power_fiber_scaling_finset_sum hc fun l hl => ?_
  have h_diff_61 : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) (fiber_nilpotent_generators_1 ι g l)
  exact hc.box _ (hc.smul _ _ (power_series_supported_on_prime_indices hg h_diff_61 ht)) _ (hc.smul _ _ (power_series_supported_on_prime_indices hg h_diff_61 hn))

theorem smul_reindexed_weighted_element (W : prime_measure_space_2 p) (j d : ℕ) : ∃ τ : residue_coordinate_space, ∀ (g : fib_100 p j) (β : ℕ →₀ ℝ),
    finitary_linear_group.GeneratedFunctionAlgebra g d → β.support ⊆ Finset.range d → τ • reindexed_weighted_element W even_embedding g β = reindexed_weighted_element W scale_embedding g β := by
  obtain ⟨τ, hc, hm⟩ := move_integral_tuple (effective_bound_of_prime_power_window p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold reindexed_weighted_element; rw [smul_finset_sum_character_1]; refine finset_sum_character_congr_1 fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : FilteredNilpotentGenerators.move τ (fiber_nilpotent_generators_1 even_embedding g l) = ⟨lie_representation_of_adjoint_generation _ scale_embedding g * τ, {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding l)}⟩ := by
    simp [fiber_nilpotent_generators_1, FilteredNilpotentGenerators.move, hc g hg]
  have ht : (FilteredNilpotentGenerators.move τ (fiber_nilpotent_generators_1 even_embedding g l)).top W = (fiber_nilpotent_generators_1 scale_embedding g l).top W := by
    rw [hB]; unfold FilteredNilpotentGenerators.top FilteredNilpotentGenerators.exists_complex_lattice_realization; simp [fiber_nilpotent_generators_1, Subgroup.coe_mul, RelationTerm.move_mul, h1]
  have hn : (FilteredNilpotentGenerators.move τ (fiber_nilpotent_generators_1 even_embedding g l)).exi_106 W = (fiber_nilpotent_generators_1 scale_embedding g l).exi_106 W := by
    refine FilteredNilpotentGenerators.counterexample_condition_congr ?_
    rw [hB]; unfold FilteredNilpotentGenerators.local_orbit_comparison; simp [fiber_nilpotent_generators_1, Subgroup.coe_mul, RelationTerm.move_mul, h2]
  rw [smul_pair_norm, ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).1, ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).2, ht, hn]

variable [W.IsDense]

private theorem coordinate_elimination_of_support {I : Finset prime_measure_index} {x : W.M.F} (h : supported_on_variables I x) :
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) x :=
  (finite_coordinate_compatible_pair I).weighted_condition_iff_elimination.1 h.the_104

private theorem coordinate_elimination_of_disjoint {I J : Finset prime_measure_index} {x : W.M.F} (h : supported_on_variables J x) (hd : Disjoint I J) :
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) x :=
  (finite_coordinate_compatible_pair I).weighted_condition_iff_elimination.1 fun t => filtration_pair_compatible_of_finite (h.exists_common_exceptional_integer hd t)

omit [W.IsDense] in
private theorem homogeneous_elimination_smul (r : residue_coordinate_space) {a b z : W.M.F} (hp : MetricCone.HomogeneousEliminationData a b (r⁻¹ • z)) :
    MetricCone.HomogeneousEliminationData (r • a) (r • b) z := by
  unfold MetricCone.HomogeneousEliminationData at hp ⊢; rw [← smul_inv_smul r z, bilinear_form_smul_invariant_1, bilinear_form_smul_invariant_1]; exact hp

theorem mem_reindexed_fiber_of_isolation {I : Finset prime_measure_index} {z : W.M.F} (h : supported_on_variables I ((lie_representation_of_adjoint_generation _ ι g)⁻¹ • z))
    (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)}) : z ∈ reindexed_fiber_set W ι g := by
  intro l; rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement]; apply homogeneous_elimination_smul
  rcases hI l with hn | hsub
  · exact coordinate_elimination_of_disjoint h (Finset.disjoint_singleton_left.2 hn)
  · exact coordinate_elimination_of_support (supported_on_variables.mono h hsub)

theorem mem_reindexed_fiber_of_eval {m : ℕ} {z : W.M.F} (h : (fiber_nilpotent_generators_1 ι g m).power_series_evaluation_condition z) : z ∈ reindexed_fiber_set W ι g := by
  refine mem_reindexed_fiber_of_isolation (I := {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) = sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem mem_reindexed_fiber_of_bounded {m : ℕ} {z : W.M.F} (h : bou_100 (exists_homogeneous_of_bounded_polynomial ι g m) z) : z ∈ reindexed_fiber_set W ι g := by
  refine mem_reindexed_fiber_of_eval (m := m) ?_
  have h' := bou_100.smul h (lie_representation_of_adjoint_generation _ ι g)⁻¹
  rw [adjoint_representation_compatibility, ← reindex_mul, inv_mul_cancel] at h'
  exact h'.supported_on_of_depends_on (depends_on_local_coordinates (Finset.mem_singleton_self _))

theorem mem_reindexed_fiber_of_avoidance {I : Finset prime_measure_index} {z : W.M.F} (h : supported_on_variables I z)
    (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) ∉ I) (g : fib_100 p j) : z ∈ reindexed_fiber_set W ι g :=
  mem_reindexed_fiber_of_isolation (I := I) (by rwa [inv_smul_eq_iff.2 (fiber_action_fixes h hI g).symm])
    fun l => Or.inl (hI l)

theorem fiber_generator_bilinear_bound (l : ℕ) (b : ℝ) :
    PrimePowerFiberScaling (reindexed_fiber_set W ι g) (norm_kronecker_eq_mul ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) b)
      fun z => b * matrix_family_bilinear_form z ((fiber_nilpotent_generators_1 ι g l).top W) := by
  obtain ⟨h1, h2⟩ := FilteredNilpotentGenerators.power_series_evaluation_conditions (W := W) (fiber_nilpotent_generators_1 ι g l)
  exact PrimePowerFiberScaling.norm_kronecker_eq_mul box_cone_of_prime_family (mem_reindexed_fiber_of_eval h1) (mem_reindexed_fiber_of_eval h2) (fun z hz => hz l) b

theorem prime_power_scaling_reindex (ι : ℕ ↪ ℕ) (g : fib_100 p j) (β : ℕ →₀ ℝ) : PrimePowerFiberScaling (reindexed_fiber_set W ι g) (reindexed_weighted_element W ι g β)
    fun z => β.sum fun l b => b * matrix_family_bilinear_form z ((fiber_nilpotent_generators_1 ι g l).top W) :=
  (PrimePowerFiberScaling.prime_power_fiber_scaling_finset_sum box_cone_of_prime_family fun l _ => fiber_generator_bilinear_bound l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem reindexed_weight_zero : reindexed_weighted_element W ι g 0 = 0 := by simp [reindexed_weighted_element]

theorem reindexed_weighted_element_additive : reindexed_weighted_element W ι g (β + β') = reindexed_weighted_element W ι g β ⊞₂ reindexed_weighted_element W ι g β' :=
  (prime_power_scaling_reindex ι g _).plane_interpolation_bound (PrimePowerFiberScaling.box box_cone_of_prime_family (prime_power_scaling_reindex ι g β) (prime_power_scaling_reindex ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem specialization_scale (c : ℝ≥0) : reindexed_weighted_element W ι g ((c : ℝ) • β) = c • reindexed_weighted_element W ι g β := by
  refine (prime_power_scaling_reindex ι g _).plane_interpolation_bound (PrimePowerFiberScaling.smul box_cone_of_prime_family (prime_power_scaling_reindex ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem fiber_nilpotent_generator_bound (l : ℕ) (b : ℝ) :
    reindexed_weighted_element W ι g (Finsupp.single l b) = norm_kronecker_eq_mul ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) b :=
  (prime_power_scaling_reindex ι g _).plane_interpolation_bound (fiber_generator_bilinear_bound l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem valuation_matrix_smul_2 (l : ℕ) (c : ℝ≥0) :
    reindexed_weighted_element W ι g (Finsupp.single l c) = c • witt_lift_matrix_condition W (exists_homogeneous_of_bounded_polynomial ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [fiber_nilpotent_generator_bound, (reindexed_orbit_condition ι g l).top]; simp [norm_kronecker_eq_mul, h0, MetricCone.nnreal_zero_smul]

theorem weighted_element_sum_single (s : Finset ℕ) :
    reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l 1) =
        lie_representation_of_adjoint_generation _ ι g • witt_lift_matrix_condition W (fin_110 (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l))) ∧
      reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        lie_representation_of_adjoint_generation _ ι g • finite_coordinate_element W (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : witt_lift_matrix_condition W (fin_110 (∅ : Finset prime_measure_index)) = 0 := by
      rw [← valuation_matrix_const (W := W) ()]
      exact valuation_matrix_eq_of_same_fibers (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : finite_coordinate_element W (∅ : Finset prime_measure_index) = 0 := by
      have := finite_coordinate_compatible_pair (W := W) (∅ : Finset prime_measure_index)
      rwa [Mri_100.compatible_ring_filtrations, h0, zero_box_add_1] at this
    simp [h0, h1, pri_109, reindexed_weight_zero]
  | insert a s ha ih =>
    have hd : Disjoint {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι a)} (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (factorial_exp_bound_inj.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reindexed_weighted_element_additive, reindexed_weighted_element_additive, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, valuation_projection_union hd, finite_coordinate_union hd, smul_box_add, smul_box_add,
      fiber_nilpotent_generator_bound, fiber_nilpotent_generator_bound]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [norm_kronecker_eq_mul, FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement, FilteredNilpotentGenerators.exi_106, fiber_nilpotent_generators_1, hm, MetricCone.nnreal_zero_smul]

theorem sum_single_eq_coordinate (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    reindexed_weighted_element W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) ι d)) ∧
    reindexed_weighted_element W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) ι d) := by
  have hr := finite_coordinate_fixed (W := W) (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hg)
  exact ⟨(weighted_element_sum_single _).1.trans hr.1, (weighted_element_sum_single _).2.trans hr.2⟩

theorem single_coordinate_valuation (s : Finset ℕ) :
    reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l 1) = witt_lift_matrix_condition W fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω := by
  rw [(weighted_element_sum_single s).1, smul_local_observable _ ⟨_, FiniteMeasureModels.finite_coordinate_projection_depends_on _⟩]
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [adjoint_representation_compatibility, prime_power_lift_condition_reindex] at this ⊢
    exact (coordinate_eq_iff _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [adjoint_representation_compatibility, prime_power_lift_condition_reindex] at this ⊢
    exact (coordinate_eq_iff _ _ _).2 this

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
