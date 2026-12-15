module

public import P.ChartMeasureEqOfTailZero_M56929

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open MetricCone Had_100 Module
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem absolute_value_bound_mono {d d' : ℕ} (h : d ≤ d') : period_map_absolute_value_bound p d ≤ period_map_absolute_value_bound p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem mem_coordinate_space_iff_support_subset {d : ℕ} {v : finite_coordinate_space p} : v ∈ period_map_absolute_value_bound p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem basis_mem_abs_bound {i d : ℕ} (h : i < d) : e p i ∈ period_map_absolute_value_bound p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem eventually_mem_coordinate_bound (v : finite_coordinate_space p) : ∀ᶠ d in atTop, v ∈ period_map_absolute_value_bound p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => mem_coordinate_space_iff_support_subset.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance finite_residue_module (d : ℕ) : Module.Finite (ZMod p) (period_map_absolute_value_bound p d) := by
  rw [period_map_absolute_value_bound, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem sup_ker_inf_eq_coordinate_space {d : ℕ} {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {φ : CommonFormallyEtaleHypersurfaceChart p} {v : finite_coordinate_space p}
    (wed_100 : v ∈ AnalyticParametrization) (hφ : φ v ≠ 0) : AnalyticParametrization ⊔ LinearMap.ker φ ⊓ period_map_absolute_value_bound p d = period_map_absolute_value_bound p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ AnalyticParametrization := AnalyticParametrization.smul_mem _ wed_100
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def subspace_comparison (AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) : ℝ :=
  (finrank (ZMod p) AnalyticParametrization + finrank (ZMod p) h_arg_12193 - 2 * finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p))) *
    Real.log p

abbrev prime_component_condition (j d : ℕ) (u : W.M.F) : Prop := bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) u
theorem prime_component_condition.mono {d d' : ℕ} {u : W.M.F} (h : prime_component_condition j d u) (hd : d ≤ d') : prime_component_condition j d' u :=
  bou_100.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem prime_component_condition.box {d : ℕ} {u u' : W.M.F} (h : prime_component_condition j d u) (h' : prime_component_condition j d u') : prime_component_condition j d (u ⊞₂ u') :=
  (box_cone_and_is_closed_of_bounded_parameters _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem even_embedding_coordinate_projection (d : ℕ) : Indep (even_coordinate_form (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p j)) (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
  refine indep_of_disjoint_supports (I := {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding d)}) (I' := prime_measure_indices (p ^ (j + 1)) even_embedding d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [even_coordinate_form, lie_preservation_equations, gram_single_eq, exists_geometric_bound_of_generators]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (even_embedding.injective (congrArg Prod.snd e))
theorem reduce_lie_equations_ne_zero (d : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := fun e =>
  (is_unit_iff_reduction_ne_zero (p := p) (n := j) 1).1 isUnit_one (by simpa [reduce_finsupp_mod_prime] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d₀ d : ℕ}
include h hG
theorem residue_condition_of_parametrization_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) : prime_component_condition j d (projective_reduction_family G AnalyticParametrization d) := (matrix_form_nonneg_of_bound h hG hB).2.1
private theorem lift_even_coordinate_form (d : ℕ) : mem_polar_cone_1 (G.up (j + 1) (even_coordinate_form (lie_preservation_equations d))) ∧ bou_100 (even_coordinate_form (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p j)) (G.up (j + 1) (even_coordinate_form (lie_preservation_equations d))) :=
  have equivariant_filtration_assignment_of_approx := (hG.lifted_filtration_properties h j.le_succ).1
  ⟨equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ (uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero d)), equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero d))⟩

theorem projective_reduction_pairing_bound_1 (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) {u : W.M.F} (hu : prime_component_condition j d₀ u) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) u = matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (absolute_value_bound_mono hd)
    have hN := lift_even_coordinate_form h hG d
    have := (polar_cone_of_indep (even_embedding_coordinate_projection d) hN.1 (x' := 0) (fun q _ => (bilinear_form_zero_left q).le) (by simpa using hN.1) hN.2
      (box_cone_and_is_closed_of_bounded_parameters _).1.zero (residue_condition_of_parametrization_bound h hG hB') (hu.mono hd)).2.1
    rw [even_coordinate_lift h hG hB', binary_sum_comm, ← ih]
    simpa using this

theorem projective_reduction_stable (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) {u u' : W.M.F} (hu : prime_component_condition j d₀ u) (hu' : prime_component_condition j d₀ u')
    (e : projective_reduction_family G AnalyticParametrization d₀ ⊞₂ u = projective_reduction_family G h_arg_12193 d₀ ⊞₂ u') (hd : d₀ ≤ d) : projective_reduction_family G AnalyticParametrization d ⊞₂ u = projective_reduction_family G h_arg_12193 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := lift_even_coordinate_form h hG d
    have step : ∀ {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} {u : W.M.F}, AnalyticParametrization ≤ period_map_absolute_value_bound p d₀ → prime_component_condition j d₀ u →
        projective_reduction_family G AnalyticParametrization (d + 1) ⊞₂ u = G.up (j + 1) (even_coordinate_form (lie_preservation_equations d)) ⊞₂ (projective_reduction_family G AnalyticParametrization d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (absolute_value_bound_mono hd)
      rw [even_coordinate_lift h hG hB, (indep_dist_and_assoc (even_embedding_coordinate_projection d) hN.1 hN.2 (residue_condition_of_parametrization_bound h hG hB) (hu.mono hd)).2,
        binary_sum_comm (projective_reduction_family G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem pairing_eq_sqrt_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) : dist (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d) = √(subspace_comparison AnalyticParametrization h_arg_12193) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := projective_reduction_family G AnalyticParametrization d)), dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, (bilinear_form_eq_intersection_formula h hG hB hB).1,
    (bilinear_form_eq_intersection_formula h hG hB' hB').1, (bilinear_form_eq_intersection_formula h hG hB hB').1, inf_idem, inf_idem, subspace_comparison]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem subspace_comparison_nonneg_1 (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) : 0 ≤ subspace_comparison AnalyticParametrization h_arg_12193 := by
  have : Module.Finite (ZMod p) AnalyticParametrization := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_arg_12193 := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) : ℝ) ≤ finrank (ZMod p) AnalyticParametrization :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) : ℝ) ≤ finrank (ZMod p) h_arg_12193 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem reduction_family_degree (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) : matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d₀) = d₀ * (j * det_scaled_evaluations_eq_smul η) := by
  rw [← residue_set_bot h hG, projective_reduction_pairing_bound_1 h hG bot_le (residue_condition_of_parametrization_bound h hG hB) hd, (bilinear_form_eq_intersection_formula h hG bot_le hB).1]
  simp
theorem bilinear_lifting_estimate (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d₀ ⊞₂ projective_reduction_family G h_arg_12193 d₀) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d₀) + matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G h_arg_12193 d₀) := by
  rw [reduction_family_degree h hG hB hd, reduction_family_degree h hG hB' hd, ← residue_set_bot h hG,
    projective_reduction_pairing_bound_1 h hG bot_le ((residue_condition_of_parametrization_bound h hG hB).box (residue_condition_of_parametrization_bound h hG hB')) hd, residue_set_bot h hG, lifting_pairing_bound h hG hB hB',
    reduction_family_degree h hG hB le_rfl, reduction_family_degree h hG hB' le_rfl]
theorem exists_compatible_lifting (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥) (hd : d₀ ≤ d) :
    projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀ = projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ lifting_coefficient_condition G d ∧
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀) = matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d) + matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G h_arg_12193 d₀) := by
  have hS := sup_le hB hB'
  have e : projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀ = lifting_coefficient_condition G d ⊞₂ projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ := by
    rw [← residue_set_bot h hG]
    exact projective_reduction_stable h hG hB bot_le (residue_condition_of_parametrization_bound h hG hB') (residue_condition_of_parametrization_bound h hG hS)
      (by rw [(bilinear_form_eq_intersection_formula h hG hB hB').2, geometric_reduction_of_scalar_tower, binary_sum_comm]) hd
  have self : ∀ x w : W.M.F, matrix_family_bilinear_form x (x ⊞₂ w) = matrix_family_bilinear_form x x + matrix_family_bilinear_form x w := fun x w => by
    rw [matrix_family_bilinear_form, dist_add_right_1, norm_add_sq_1, pairing_self_eq_norm_sq]; ring
  refine ⟨e.trans (binary_sum_comm _ _), ?_⟩
  rw [e, self, reduction_family_degree h hG hS hd, reduction_family_degree h hG hB' hd, reduction_family_degree h hG (hB.trans (absolute_value_bound_mono hd)) le_rfl]
  nth_rw 2 [← residue_set_bot h hG]
  rw [reduction_family_degree h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem generated_function_algebra_one (d : ℕ) : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem fiber_add_reduction_eq_zero (d₀ : ℕ) : fiber_measure_element D η l (1 : fib_100 p j) d₀ ⊞₂ reduction_coefficient G d₀ = 0 :=
  (binary_sum_comm _ _).trans (compatible_of_generated_action h hG (generated_function_algebra_one d₀)).1
theorem weighted_matrix_of_scale_le (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d₀) (fiber_measure_element D η l (1 : fib_100 p j) d₀) (projective_reduction_family G AnalyticParametrization d) := (compatible_of_generated_action h hG (generated_function_algebra_one d₀)).2.2.2.1 AnalyticParametrization d hB hd
theorem homogeneous_elimination_of_le (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) : MetricCone.HomogeneousEliminationData (fiber_measure_element D η l (1 : fib_100 p j) d₀) (reduction_coefficient G d₀) (projective_reduction_family G AnalyticParametrization d) :=
  MetricCone.HomogeneousEliminationData.symm (((compatible_of_generated_action h hG (generated_function_algebra_one d₀)).1.filtration_split_iff _).1 (weighted_matrix_of_scale_le h hG hB hd))
theorem reduction_pairing_stable (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d₀ ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d₀) =
      matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d₀) + matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (fiber_measure_element D η l (1 : fib_100 p j) d₀) :=
  MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (fiber_add_reduction_eq_zero h hG d₀) (homogeneous_elimination_of_le h hG hB' le_rfl) (homogeneous_elimination_of_le h hG hB hd)
theorem pairing_add_fiber_eq_zero (hB : AnalyticParametrization ≤ h_arg_12193) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d₀ ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := homogeneous_elimination_of_le h hG hA hd
  rw [reduction_coefficient, projective_reduction_pairing_bound_1 h hG hA (residue_condition_of_parametrization_bound h hG le_rfl) hd, (bilinear_form_eq_intersection_formula h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [reduction_pairing_stable h hG hA hB' hd, projective_reduction_pairing_bound_1 h hG hA (residue_condition_of_parametrization_bound h hG hB') hd, (bilinear_form_eq_intersection_formula h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
