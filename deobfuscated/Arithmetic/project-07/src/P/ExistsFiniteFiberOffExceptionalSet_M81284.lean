module

public import P.ExistsFractionOfAdjoinEq_M60767
import P.PrimeMeasureConditionIff_M57842
import P.InvFunApplyProjectiveLift_M19633

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 ResidueLinearAlgebra
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem uniformization_even_coordinates (g : fib_100 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    siegel_uniformization_1 fun ω α => even_coordinate_form (exists_fraction_of_adjoin_eq g (i α)) ω := siegel_uniformization_torsion_orbit_sum even_embedding g i
theorem even_embedding_coordinate_form (g : fib_100 p j) (l : ℕ) : (fiber_nilpotent_generators_1 even_embedding g l).Is (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) := reindexed_orbit_condition even_embedding g l
theorem uniformization_of_reduction_ne_zero {a : weighted_polynomial_submodule_of_lattice_pairs p j} (h : reduce_finsupp_mod_prime a ≠ 0) : siegel_uniformization_1 (even_coordinate_form a) :=
  (joint_iff_marginals_and_independence.1 (siegel_uniformization_of_reduction even_embedding (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
include h hG
theorem fiber_reduction_congr (g g' : fib_100 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' s')) :
    fiber_reduction_term G g s = fiber_reduction_term G g' s' := span_eq_implies_subspace_eq (lift_condition_of_prime_power_window h hG) e
theorem lifting_coefficient_eq_fiber_term (g : fib_100 p j) : ∀ᶠ d in atTop, (fiber_subobject_action W j).adjoint_sub_eq_smul_imaginary_unit g (lifting_coefficient_condition G d) = lifting_coefficient_condition G d ∧ lifting_coefficient_condition G d = fiber_reduction_term G g (Finset.range d) :=
  (finitary_linear_group.eventually_finitary_condition g).mono fun d hd => have range := generated_space_eq (ι := even_embedding) (lift_condition_of_prime_power_window h hG) hd
    ⟨(fiber_action_eq_lie_smul g _).trans ((smul_orbit_eq_mul (lift_condition_of_prime_power_window h hG).equivariant_filtration_assignment_of_approx.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem weighted_pairing_eq_sum_mul {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) = (β.sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) :=
  (congrArg (matrix_family_bilinear_form · _) (generated_space_eq (lift_condition_of_prime_power_window h hG) hg)).trans (weighted_pairing_eq_total_mul (lift_condition_of_prime_power_window h hG) hβ)
theorem weight_reindex_even (g : fib_100 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) = (β.sum fun _ b => b) * (j * det_scaled_evaluations_eq_smul η) :=
  (eventually_generated_and_support g β).mono fun _ hd => weighted_pairing_eq_sum_mul h hG hd.1 hd.2
theorem weighted_bilinear_form_bound {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : fiber_weight_condition d g β u) : matrix_family_bilinear_form (lifting_coefficient_condition G d) u ≤ matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β) :=
  (pairing_le_total_weight_mul (lift_condition_of_prime_power_window h hG) hg hβ hu).trans_eq (weighted_pairing_eq_sum_mul h hG hg hβ).symm
private theorem pairing_reindexed_weight {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (β v)) := by
  have local_derivation_defect_le : lifting_coefficient_condition G d ∈ reindexed_fiber_set W even_embedding g :=
    Set.mem_of_eq_of_mem (generated_space_eq (lift_condition_of_prime_power_window h hG) hg) (mem_reindexed_fiber (lift_condition_of_prime_power_window h hG).equivariant_filtration_assignment_of_approx.eqv)
  rw [(fiber_generator_pairing_bound even_embedding g C β).independent_sum_matrix_estimate _ local_derivation_defect_le]
  exact Finset.sum_congr rfl fun v _ => ((prime_power_scaling_reindex even_embedding g (β v)).independent_sum_matrix_estimate _ local_derivation_defect_le).symm
theorem compare_generated_weighted_elements {d : ℕ} {g : fib_100 p j} (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : fiber_weight_condition d g β u) (hu' : fiber_weight_condition d g β' u')
    (e : matrix_family_bilinear_form (lifting_coefficient_condition G d) u = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β)) (e' : matrix_family_bilinear_form (lifting_coefficient_condition G d) u' = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g β')) :
    fiber_weight_condition d g (β + β') (u ⊞₂ u') ∧ matrix_family_bilinear_form (lifting_coefficient_condition G d) (u ⊞₂ u') = matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (β + β')) ∧
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (u ⊞₂ u') = matrix_family_bilinear_form (lifting_coefficient_condition G d) u + matrix_family_bilinear_form (lifting_coefficient_condition G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := weighted_bilinear_form_bound h hG hg supp (ResidueLinearAlgebra.compare_generated_weighted_elements hu hu')
  have lower := pairing_box_add_of_opposite (lifting_coefficient_condition G d) u u'
  have add : matrix_family_bilinear_form (lifting_coefficient_condition G d) (reindexed_weighted_element W even_embedding g (β + β')) = matrix_family_bilinear_form (lifting_coefficient_condition G d) u + matrix_family_bilinear_form (lifting_coefficient_condition G d) u' := by
    rw [e, e', weighted_pairing_eq_sum_mul h hG hg supp, weighted_pairing_eq_sum_mul h hG hg hβ, weighted_pairing_eq_sum_mul h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨ResidueLinearAlgebra.compare_generated_weighted_elements hu hu', by linarith, by linarith⟩
theorem fiber_weight_even_embedding (g : fib_100 p j) (β : ℕ →₀ ℝ) : fiber_weight_condition_1 G g β (reindexed_weighted_element W even_embedding g β) :=
  (eventually_generated_and_support g β).mono fun _ hd => ⟨fiber_weight_condition_reindex hd.1 hd.2, rfl⟩
theorem fiber_weight_zero (g : fib_100 p j) {y : W.M.F} (hy : prime_level_condition_1 p j y) : fiber_weight_condition_1 G g 0 y :=
  (finitary_linear_group.eventually_finitary_condition g).mono fun d hd => ⟨fibre_weight_zero_of_prime_level hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := lift_condition_of_prime_power_window h hG
    rw [reindexed_weight_zero, bilinear_form_zero_right]
    exact bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges (fun l => off _) d).symm (filtration_mem_polar nice.equivariant_filtration_assignment_of_approx)
      ((generated_space_eq nice hd).symm ▸ depends_on_prime_indices nice.equivariant_filtration_assignment_of_approx.eqv hd) on⟩
theorem fiber_single_of_pairing_eq (g : fib_100 p j) (i : ℕ) {x : ReductionCompatible W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • witt_lift_matrix_condition W E)
    (hip : ∀ L, siegel_uniformization_1 L → matrix_family_bilinear_form (x L) (G.up (j + 1) L) = ϱ * (j * det_scaled_evaluations_eq_smul η)) :
    fiber_weight_condition_1 G g (Finsupp.single i ϱ) (x (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  filter_upwards [eventually_generated_and_support g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨coordinate_form_eq_pairing hd.1 hi hx hle, ?_⟩
  have nice := lift_condition_of_prime_power_window h hG
  rw [weighted_pairing_eq_sum_mul h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (uniformization_of_reindexed_orbit even_embedding g i), matrix_family_pairing_comm (x _),
    ← subspace_pairing_eq_orbit_pairing nice.equivariant_filtration_assignment_of_approx (Finset.mem_range.2 hi) (hx.exists_base_coordinates_of_galois_stable_line (uniformization_of_reindexed_orbit even_embedding g i)), ← generated_space_eq nice hd.1]
  rfl
theorem fiber_weight_condition_1.box {g : fib_100 p j} {β β'} {u u' : W.M.F} (hu : fiber_weight_condition_1 G g β u) (hu' : fiber_weight_condition_1 G g β' u') :
    fiber_weight_condition_1 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_generated_and_support g β, eventually_generated_and_support g β'] with d a a' b b'
  exact (compare_generated_weighted_elements h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem fiber_weight_condition_1.smul {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) (c : ℝ≥0) : fiber_weight_condition_1 G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨fiber_weight_condition_smul hd.1 c, by rw [specialization_scale, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, hd.2]⟩
theorem fiber_weight_condition_1.invariant_family_of_coefficient_bounds {g : fib_100 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, fiber_weight_condition_1 G g β (u i)) (N : ℕ) : fiber_weight_condition_1 G g β (disjoint_average_norm_dist_bounds u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, eventually_generated_and_support g β] with d a b
  have prec := fiber_weight_condition_average (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (weighted_bilinear_form_bound h hG b.1 b.2 prec) ?_⟩
  have lower := (average_pairing_and_variance u N).1 (lifting_coefficient_condition G d)
  rw [Finset.sum_congr rfl fun i hi => (matrix_family_pairing_comm _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (matrix_family_pairing_comm _ _)
theorem fiber_weight_condition_1.exi_113 {g : fib_100 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, fiber_weight_condition_1 G g (β v) (z v)) (s) :
    fiber_weight_condition_1 G g (∑ v ∈ C, β v) (real_place_factor p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, eventually_generated_and_support g (∑ v ∈ C, β v)] with d a b
  have prec := fiber_weight_condition_sum (fun v wed_100 => (a v wed_100).1) s
  refine ⟨prec, le_antisymm (weighted_bilinear_form_bound h hG b.1 b.2 prec) ?_⟩
  rw [pairing_reindexed_weight h hG b.1, ← Finset.sum_congr rfl fun v wed_100 => (a v wed_100).2]
  exact sum_pairing_le_place_factor _
theorem fiber_weight_condition_1.move {g : fib_100 p j} {β} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) (g' : fib_100 p j) :
    fiber_weight_condition_1 G (g' * g) β (lie_representation_of_adjoint_generation _ even_embedding g' • u) := by
  filter_upwards [hu, eventually_generated_and_support g β, finitary_linear_group.eventually_finitary_condition g', lifting_coefficient_eq_fiber_term h hG g'] with d a b hg' fix
  refine ⟨fiber_weight_condition_mul b.1 b.2 hg' a.1, ?_⟩
  rw [← group_action_on_reindexed_element, ← fix.1, fiber_action_eq_lie_smul, bilinear_form_smul_invariant_1, bilinear_form_smul_invariant_1, a.2]
theorem fiber_weight_condition_1.congr {g g' : fib_100 p j} {β β'} {u : W.M.F} (hu : fiber_weight_condition_1 G g β u) (e : reindexed_weighted_element W even_embedding g β = reindexed_weighted_element W even_embedding g' β') :
    fiber_weight_condition_1 G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((eventually_generated_and_support g β).and (eventually_generated_and_support g' β')).exists
  obtain ⟨τ, flip⟩ := smul_reindexed_weighted_element W j d
  have e' : reindexed_weighted_element W scale_embedding g β = reindexed_weighted_element W scale_embedding g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [fiber_weight_condition_1, fiber_weight_condition, e, e'] using hu
theorem fiber_weight_of_span_eq (g g' : fib_100 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : reindexed_weighted_element W even_embedding g β = reindexed_weighted_element W even_embedding g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', specialization_scale, specialization_scale, single_coordinate_valuation, single_coordinate_valuation]
  refine congrArg _ (valuation_matrix_eq_of_same_fibers (fun _ _ sta_101 => funext fun i => quadratic_orbit_observable ?_ _ _ sta_101)
    fun _ _ sta_101 => funext fun i => quadratic_orbit_observable ?_ _ _ sta_101)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem fiber_closed_box_cone (g : fib_100 p j) : BoxCone (local_model_submodule_2 G g) ∧ IsClosed (local_model_submodule_2 G g) :=
  ⟨BoxCone.exists_seq_lift_with_algebraic_extension ⟨⟨0, reindexed_weight_zero (W := W) ▸ fiber_weight_even_embedding h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : MeasureUltralimitData (fiber_subobject_action W j) (lifting_coefficient_condition G))
theorem fiber_map_dist_and_add {g : fib_100 p j} {u u' : W.M.F} (hu : u ∈ local_model_submodule_2 G g) (hu' : u' ∈ local_model_submodule_2 G g) :
    dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' ∧ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (u ⊞₂ u') = T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u ⊞₂ T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u' ∧
      matrix_family_bilinear_form (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = matrix_family_bilinear_form u u' := by
  have norm : ∀ x, isi_100 (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit x) = isi_100 x := fun x => (Mri_100.pairing_le_and_norm_eq _ _ _ x x).2
  have exists_eval_growth_lipschitz : LipschitzWith 1 T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit x) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit y) := (Mri_100.pairing_le_and_norm_eq _ _ _ x y).1
      rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, norm, norm]
      linarith)
  have cont := exists_eval_growth_lipschitz.continuous
  have iso : dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit q.1) (T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.transfer_dist_and_add_of_eventually_additive ?_).1
    filter_upwards [hx, hx', eventually_generated_and_support g β, eventually_generated_and_support g β'] with d a a' b b'
    exact (compare_generated_weighted_elements h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, map_cone_add_of_dist_eq exists_eval_growth_lipschitz T.map_nnreal_smul_1 iso, by rw [matrix_family_bilinear_form, matrix_family_bilinear_form, norm, norm, iso]⟩
theorem adjoint_local_model_bound {g : fib_100 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ local_model_submodule_2 G g) (N : ℕ) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (disjoint_average_norm_dist_bounds u N) = disjoint_average_norm_dist_bounds (fun i => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (u i)) N :=
  map_average_bounds ((fiber_closed_box_cone h hG g).1.clo_100 isClosed_closure) (fun _ hx _ hy => (fiber_map_dist_and_add h hG T hx hy).1) hu N
theorem transfer_pair_sum_eq_card_smul {g : fib_100 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, fiber_weight_condition_1 G g (β v) (z v)) (s) :
    T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (real_place_factor p C z s) = real_place_factor p C (fun v => T.transfer_invariant_valuation_predicate.adjoint_sub_eq_smul_imaginary_unit (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [fiber_weight_condition_1.exi_113 h hG C hz s, (eventually_all_finset C).2 hz, finitary_linear_group.eventually_finitary_condition g] with d a b hg
  rw [a.2, pairing_reindexed_weight h hG hg, Finset.sum_congr rfl fun v wed_100 => (b v wed_100).2]

end Ari_102.PrimeLocalAnalysis
