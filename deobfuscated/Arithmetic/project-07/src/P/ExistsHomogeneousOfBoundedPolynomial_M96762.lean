module

public import P.FlatConditionTranspose_M03472
public import P.NormKroneckerEqMul_M72247

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : fib_100 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem effective_bound_of_prime_power_window (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev exists_homogeneous_of_bounded_polynomial (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := gram_form_eq_quadratic_of_sum _ ι (exists_fraction_of_adjoin_eq g l)

theorem siegel_uniformization_torsion_orbit_sum (ι : ℕ ↪ ℕ) (g : fib_100 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    siegel_uniformization_1 fun ω α => exists_homogeneous_of_bounded_polynomial ι g (i α) ω := by
  have := (uniformization_row_sum (effective_bound_of_prime_power_window p j) (i.trans ι)).prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g)
  simp only [← reindex_embedded_generator (effective_bound_of_prime_power_window p j)]
  exact this
theorem uniformization_orbit_matrix (ι : ℕ ↪ ℕ) (g : fib_100 p j) (s : Finset ℕ) : siegel_uniformization_1 fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω :=
  siegel_uniformization_torsion_orbit_sum ι g (Function.Embedding.subtype _)
theorem uniformization_of_reindexed_orbit (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : siegel_uniformization_1 (exists_homogeneous_of_bounded_polynomial ι g l) :=
  (joint_iff_marginals_and_independence.1 (uniformization_orbit_matrix ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem reindexed_orbit_condition (ι : ℕ ↪ ℕ) (g : fib_100 p j) (l : ℕ) : (fiber_nilpotent_generators_1 ι g l).Is (exists_homogeneous_of_bounded_polynomial ι g l) := by
  rw [FilteredNilpotentGenerators.Is, exists_homogeneous_of_bounded_polynomial, ← reindex_embedded_generator (effective_bound_of_prime_power_window p j), ker_reindex_eq_move, factorial_exp_bound_spec (effective_bound_of_prime_power_window p j)]
  rfl
theorem orbit_matrix_mul (g' : fib_100 p j) (l : ℕ) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g') (exists_homogeneous_of_bounded_polynomial ι g l) = exists_homogeneous_of_bounded_polynomial ι (g' * g) l :=
  residue_coordinate_equivariance ι (effective_bound_of_prime_power_window p j) g' _
theorem orbit_matrix_reindex (ι : ℕ ↪ ℕ) (g : fib_100 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω) fun ω (l : t) => exists_homogeneous_of_bounded_polynomial ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => exists_geometric_bound_of_generators (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) : Finset prime_measure_index) : Set prime_measure_index) := fun s _ _ e =>
    funext fun l => depends_on_local_coordinates (Finset.mem_image_of_mem (fun l => sum_sq_norm_inner_matrix_mul_vec_eq _ (ι l)) l.2) e
  have := (indep_of_disjoint_supports (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (factorial_exp_bound_inj.1 e)).2 h)).prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation _ ι g)
  simp only [← reindex_embedded_generator (effective_bound_of_prime_power_window p j)]
  exact this

theorem fiber_action_fixes {I : Finset prime_measure_index} {z : W.M.F} (h : supported_on_variables I z) (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) ∉ I)
    (g : fib_100 p j) : lie_representation_of_adjoint_generation _ ι g • z = z :=
  let ⟨d, hd⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  h _ _ (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hd) (disjoint_of_disjoint_embedding_ranges hI d)
theorem power_series_supported_on_prime_indices (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (fiber_nilpotent_generators_1 ι g l).power_series_evaluation_condition z) :
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) ι d) z := by
  have := (supported_on_variables.mono h (Finset.singleton_subset_iff.2 (mem_index_set_iff.2 ⟨l, hl, rfl⟩))).renaming
    (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hg)
  exact smul_inv_smul (lie_representation_of_adjoint_generation _ ι g) z ▸ this

def reindexed_fiber_set (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) (g : fib_100 p j) : Set W.M.F :=
  {z | ∀ l, MetricCone.HomogeneousEliminationData ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) z}
theorem box_cone_of_prime_family : BoxCone (reindexed_fiber_set W ι g) :=
  ⟨fun _ => vanishes_iff_of_homogeneous_elimination _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (FilteredNilpotentGenerators.adj_100 _) (hy l)⟩

theorem finite_coordinate_fixed {a : residue_coordinate_space} {I : Finset prime_measure_index} (h : Renaming a.1 I) :
    a • witt_lift_matrix_condition W (fin_110 I) = witt_lift_matrix_condition W (fin_110 I) ∧ a • finite_coordinate_element W I = finite_coordinate_element W I :=
  ⟨(FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (configuration_space.F Y)) h.move_prefix_image.1),
    (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨a, I⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices I) h.move_prefix_image.2).trans (one_smul _ _)⟩
theorem smul_pair_norm (a : residue_coordinate_space) (n n' : W.M.F) (b : ℝ) : a • norm_kronecker_eq_mul n n' b = norm_kronecker_eq_mul (a • n) (a • n') b := by
  rw [norm_kronecker_eq_mul, smul_box_add, smul_comm, smul_comm a, norm_kronecker_eq_mul]
theorem group_action_on_reindexed_element (g' : fib_100 p j) : lie_representation_of_adjoint_generation _ ι g' • reindexed_weighted_element W ι g β = reindexed_weighted_element W ι (g' * g) β := by
  rw [reindexed_weighted_element, smul_finset_sum_character_1]
  refine finset_sum_character_congr_1 fun l _ => ?_
  rw [smul_pair_norm, ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).1, ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).2, fiber_nilpotent_generators_1, fiber_nilpotent_generators_1, map_mul]
  rfl
theorem reindexed_weighted_variables (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hβ : β.support ⊆ Finset.range d) :
    supported_on_variables (prime_measure_indices (p ^ (j + 1)) ι d) (reindexed_weighted_element W ι g β) :=
  have cone := (supported_box_cone_and_closed (X := W.M.F) (prime_measure_indices (p ^ (j + 1)) ι d)).1
  cone.prime_power_fiber_scaling_finset_sum fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (power_series_supported_on_prime_indices hg hl' (FilteredNilpotentGenerators.power_series_evaluation_conditions _).1)) _
      (cone.smul _ _ (power_series_supported_on_prime_indices hg hl' (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2))
theorem smul_reindexed_weighted_element (W : prime_measure_space_2 p) (j d : ℕ) : ∃ τ : residue_coordinate_space, ∀ (g : fib_100 p j) (β : ℕ →₀ ℝ), finitary_linear_group.GeneratedFunctionAlgebra g d →
    β.support ⊆ Finset.range d → τ • reindexed_weighted_element W even_embedding g β = reindexed_weighted_element W scale_embedding g β := by
  obtain ⟨τ, comm, move⟩ := move_integral_tuple (effective_bound_of_prime_power_window p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [reindexed_weighted_element, smul_finset_sum_character_1]
  refine finset_sum_character_congr_1 fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((fiber_nilpotent_generators_1 even_embedding g l).move τ).exists_complex_lattice_realization = (fiber_nilpotent_generators_1 scale_embedding g l).exists_complex_lattice_realization := by
    rw [FilteredNilpotentGenerators.exists_complex_lattice_realization, FilteredNilpotentGenerators.move, fiber_nilpotent_generators_1, comm g hg, Subgroup.coe_mul, RelationTerm.move_mul, e]; rfl
  have local_orbit_comparison : ((fiber_nilpotent_generators_1 even_embedding g l).move τ).local_orbit_comparison = (fiber_nilpotent_generators_1 scale_embedding g l).local_orbit_comparison := by
    rw [FilteredNilpotentGenerators.local_orbit_comparison, FilteredNilpotentGenerators.move, fiber_nilpotent_generators_1, comm g hg, Subgroup.coe_mul, RelationTerm.move_mul, e']; rfl
  rw [smul_pair_norm, ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).1, ← (FilteredNilpotentGenerators.moved_locus_eq_smul _ _).2, FilteredNilpotentGenerators.counterexample_condition_congr local_orbit_comparison, FilteredNilpotentGenerators.top, var, ← FilteredNilpotentGenerators.top]

variable [W.IsDense]
theorem mem_reindexed_fiber_of_isolation {I : Finset prime_measure_index} {z : W.M.F} (h : supported_on_variables I ((lie_representation_of_adjoint_generation _ ι g)⁻¹ • z))
    (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)}) : z ∈ reindexed_fiber_set W ι g := fun l =>
  ((FilteredNilpotentGenerators.adj_100 _).filtration_split_iff z).1 ((hI l).elim
    (fun hl => FilteredNilpotentGenerators.local_affine_relation (h.exists_common_exceptional_integer (Finset.disjoint_singleton_left.2 hl))) fun hl => FilteredNilpotentGenerators.weighted_condition_of_power_series (h.mono hl))
theorem mem_reindexed_fiber_of_eval {m : ℕ} {z : W.M.F} (h : (fiber_nilpotent_generators_1 ι g m).power_series_evaluation_condition z) : z ∈ reindexed_fiber_set W ι g :=
  mem_reindexed_fiber_of_isolation h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (factorial_exp_bound_inj.1 (Finset.mem_singleton.1 e)))
theorem mem_reindexed_fiber_of_bounded {m : ℕ} {z : W.M.F} (h : bou_100 (exists_homogeneous_of_bounded_polynomial ι g m) z) : z ∈ reindexed_fiber_set W ι g :=
  mem_reindexed_fiber_of_eval (h.on (reindexed_orbit_condition ι g m).ge)
theorem mem_reindexed_fiber_of_avoidance {I : Finset prime_measure_index} {z : W.M.F} (h : supported_on_variables I z) (hI : ∀ l, sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l) ∉ I)
    (g : fib_100 p j) : z ∈ reindexed_fiber_set W ι g :=
  mem_reindexed_fiber_of_isolation (I := I) (by rwa [← map_inv, fiber_action_fixes h hI]) fun l => .inl (hI l)

theorem fiber_generator_bilinear_bound (l : ℕ) (b : ℝ) : PrimePowerFiberScaling (reindexed_fiber_set W ι g) (norm_kronecker_eq_mul ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) b)
    fun z => b * matrix_family_bilinear_form z ((fiber_nilpotent_generators_1 ι g l).top W) :=
  PrimePowerFiberScaling.norm_kronecker_eq_mul box_cone_of_prime_family (mem_reindexed_fiber_of_eval (FilteredNilpotentGenerators.power_series_evaluation_conditions _).1) (mem_reindexed_fiber_of_eval (FilteredNilpotentGenerators.power_series_evaluation_conditions _).2) (fun _ hz => hz l) b
theorem prime_power_scaling_reindex (ι : ℕ ↪ ℕ) (g : fib_100 p j) (β : ℕ →₀ ℝ) : PrimePowerFiberScaling (reindexed_fiber_set W ι g) (reindexed_weighted_element W ι g β)
    fun z => β.sum fun l b => b * matrix_family_bilinear_form z ((fiber_nilpotent_generators_1 ι g l).top W) :=
  PrimePowerFiberScaling.prime_power_fiber_scaling_finset_sum box_cone_of_prime_family fun l _ => fiber_generator_bilinear_bound l (β l)

omit [W.IsDense] in
theorem reindexed_weight_zero : reindexed_weighted_element W ι g 0 = 0 := sum_character_empty _
theorem reindexed_weighted_element_additive : reindexed_weighted_element W ι g (β + β') = reindexed_weighted_element W ι g β ⊞₂ reindexed_weighted_element W ι g β' :=
  (prime_power_scaling_reindex ι g _).plane_interpolation_bound ((prime_power_scaling_reindex ι g β).box box_cone_of_prime_family (prime_power_scaling_reindex ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem specialization_scale (c : ℝ≥0) : reindexed_weighted_element W ι g ((c : ℝ) • β) = c • reindexed_weighted_element W ι g β :=
  (prime_power_scaling_reindex ι g _).plane_interpolation_bound ((prime_power_scaling_reindex ι g β).smul box_cone_of_prime_family c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem fiber_nilpotent_generator_bound (l : ℕ) (b : ℝ) :
    reindexed_weighted_element W ι g (Finsupp.single l b) = norm_kronecker_eq_mul ((fiber_nilpotent_generators_1 ι g l).top W) ((fiber_nilpotent_generators_1 ι g l).exi_106 W) b :=
  (prime_power_scaling_reindex ι g _).plane_interpolation_bound (fiber_generator_bilinear_bound l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem valuation_matrix_smul_2 (l : ℕ) (c : ℝ≥0) : reindexed_weighted_element W ι g (Finsupp.single l c) = c • witt_lift_matrix_condition W (exists_homogeneous_of_bounded_polynomial ι g l) := by
  rw [fiber_nilpotent_generator_bound, norm_kronecker_eq_mul, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), MetricCone.nnreal_zero_smul,
    box_zero_eq_top, (reindexed_orbit_condition ι g l).top]

theorem weighted_element_sum_single (s : Finset ℕ) :
    reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l 1) = lie_representation_of_adjoint_generation _ ι g • witt_lift_matrix_condition W (fin_110 (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l))) ∧
    reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l (-1)) = lie_representation_of_adjoint_generation _ ι g • finite_coordinate_element W (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : witt_lift_matrix_condition W (fin_110 ∅) = 0 :=
      (valuation_matrix_eq_of_same_fibers (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (valuation_matrix_const ())
    have neg : finite_coordinate_element W ∅ = 0 := by simpa [Mri_100.compatible_ring_filtrations, top] using finite_coordinate_compatible_pair (W := W) ∅
    simp [reindexed_weight_zero, top, neg, pri_109]
  | insert a s ha ih =>
    have hd : Disjoint {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι a)} (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l)) := by
      simpa [factorial_exp_bound_inj] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reindexed_weighted_element_additive, reindexed_weighted_element_additive, ih.1, ih.2, fiber_nilpotent_generator_bound, fiber_nilpotent_generator_bound,
      Finset.image_insert, Finset.insert_eq, valuation_projection_union hd, finite_coordinate_union hd, smul_box_add, smul_box_add, FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement]
    simp [norm_kronecker_eq_mul, fiber_nilpotent_generators_1, FilteredNilpotentGenerators.exi_106, Real.toNNReal_of_nonpos]
theorem sum_single_eq_coordinate (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) :
    reindexed_weighted_element W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) ι d)) ∧
    reindexed_weighted_element W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) ι d) :=
  have fixed := finite_coordinate_fixed (W := W) (renaming_of_generated_algebra ι (effective_bound_of_prime_power_window p j) hg)
  ⟨(weighted_element_sum_single _).1.trans fixed.1, (weighted_element_sum_single _).2.trans fixed.2⟩
theorem single_coordinate_valuation (s : Finset ℕ) :
    reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l 1) = witt_lift_matrix_condition W fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω := by
  have names : witt_lift_matrix_condition W (fin_110 (s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (ι l))) =
      witt_lift_matrix_condition W fun ω (l : s) => exists_geometric_bound_of_generators (p ^ (j + 1)) (ι l) ω := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      depends_on_local_coordinates (Finset.mem_image_of_mem (fun l => sum_sq_norm_inner_matrix_mul_vec_eq _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have sta_101 : Setoid.ker (exists_geometric_bound_of_generators (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [factorial_exp_bound_spec (effective_bound_of_prime_power_window p j)] at sta_101
    exact congrFun sta_101 ⟨_, Finset.mem_singleton_self _⟩
  rw [(weighted_element_sum_single s).1, names]
  simp only [← reindex_embedded_generator (effective_bound_of_prime_power_window p j)]
  exact smul_local_observable _ (uniformization_row_sum (effective_bound_of_prime_power_window p j) ((Function.Embedding.subtype _).trans ι)).1

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
