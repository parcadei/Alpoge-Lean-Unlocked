module

public import P.ChartMeasureEqOfTailZero_M58821

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 Module

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem absolute_value_bound_mono {d d' : ℕ} (h : d ≤ d') : period_map_absolute_value_bound p d ≤ period_map_absolute_value_bound p d' := PrimeMeasureTheory_1.absolute_value_bound_mono h

theorem mem_coordinate_space_iff_support_subset {d : ℕ} {v : finite_coordinate_space p} : v ∈ period_map_absolute_value_bound p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem basis_mem_abs_bound {i d : ℕ} (h : i < d) : e p i ∈ period_map_absolute_value_bound p d :=
  mem_coordinate_space_iff_support_subset.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem eventually_mem_coordinate_bound (v : finite_coordinate_space p) : ∀ᶠ d in atTop, v ∈ period_map_absolute_value_bound p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => mem_coordinate_space_iff_support_subset.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance finite_residue_module (d : ℕ) : Module.Finite (ZMod p) (period_map_absolute_value_bound p d) := by
  rw [period_map_absolute_value_bound, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem sup_ker_inf_eq_coordinate_space {d : ℕ} {AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)} (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {φ : CommonFormallyEtaleHypersurfaceChart p}
    {v : finite_coordinate_space p} (wed_100 : v ∈ AnalyticParametrization) (hφ : φ v ≠ 0) : AnalyticParametrization ⊔ LinearMap.ker φ ⊓ period_map_absolute_value_bound p d = period_map_absolute_value_bound p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (AnalyticParametrization.smul_mem _ wed_100)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB wed_100))⟩)
  simp [LinearMap.mem_ker, hφ]

def subspace_comparison (AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)) : ℝ :=
  (finrank (ZMod p) AnalyticParametrization + finrank (ZMod p) h_arg_12193 -
    2 * finrank (ZMod p) (AnalyticParametrization ⊓ h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p))) * Real.log p

abbrev prime_component_condition (j d : ℕ) (u : W.M.F) : Prop := bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) u

theorem prime_component_condition.mono {d d' : ℕ} {u : W.M.F} (h : prime_component_condition j d u) (hd : d ≤ d') : prime_component_condition j d' u :=
  bou_100.mono h <| PrimeMeasureTheory_1.trace_bound_observable_of_projection fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem prime_component_condition.box {d : ℕ} {u u' : W.M.F} (h : prime_component_condition j d u) (h' : prime_component_condition j d u') :
    prime_component_condition j d (u ⊞₂ u') := fun g hg => by rw [smul_box_add, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem even_embedding_coordinate_projection (d : ℕ) : Indep (even_coordinate_form (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p j)) (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) :=
  indep_of_disjoint_supports (PrimeMeasureTheory_1.depends_on_reindexed_support even_embedding Finsupp.support_single_subset)
    (PrimeMeasureTheory_1.finite_coordinate_projection_depends_on _)
    (PrimeMeasureTheory_1.disjoint_embedded_prime_indices (s := {d}) (t := Finset.range d) (by simp))

theorem reduce_lie_equations_ne_zero (d : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p j) ≠ 0 := by
  rw [PrimeMeasureTheory_1.reduce_lie_equation]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G)
  {AnalyticParametrization h_arg_12193 : Submodule (ZMod p) (finite_coordinate_space p)} {d₀ d : ℕ}

include h hG

theorem residue_condition_of_parametrization_bound (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) : prime_component_condition j d (projective_reduction_family G AnalyticParametrization d) := (matrix_form_nonneg_of_bound h hG hB).2.1

private theorem projective_pairing_bound_1 (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) {u : W.M.F} (hu : prime_component_condition j d u) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization (d + 1)) u = matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) u ∧
      projective_reduction_family G AnalyticParametrization (d + 1) ⊞₂ u = G.up (j + 1) (even_coordinate_form (lie_preservation_equations d)) ⊞₂ (projective_reduction_family G AnalyticParametrization d ⊞₂ u) := by
  have read := (hG.lifted_filtration_properties h j.le_succ).1
  have hN : mem_polar_cone_1 (G.up (j + 1) (even_coordinate_form (lie_preservation_equations d))) := read.preserved_under_nonneg_shift _ (PrimeMeasureTheory_1.siegel_uniformization_of_fibre 1 d)
  have := polar_cone_of_indep (even_embedding_coordinate_projection d) hN (fun q _ => (bilinear_form_zero_left q).le) (by rwa [box_zero_eq_top])
    (read.eqv.exists_base_coordinates_of_galois_stable_line (PrimeMeasureTheory_1.siegel_uniformization_of_fibre 1 d)) (fun g _ => pri_109 g) (residue_condition_of_parametrization_bound h hG hB) hu
  rw [zero_box_add_1, bilinear_form_zero_right, zero_add, box_zero_eq_top] at this
  rw [even_coordinate_lift h hG hB, binary_sum_comm (projective_reduction_family G AnalyticParametrization d)]
  exact this.2

theorem projective_reduction_pairing_bound_1 (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) {u : W.M.F} (hu : prime_component_condition j d₀ u) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) u = matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(projective_pairing_bound_1 h hG (hB.trans (absolute_value_bound_mono hd)) (prime_component_condition.mono hu hd)).1, ih]

theorem projective_reduction_stable (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) {u u' : W.M.F} (hu : prime_component_condition j d₀ u)
    (hu' : prime_component_condition j d₀ u') (e : projective_reduction_family G AnalyticParametrization d₀ ⊞₂ u = projective_reduction_family G h_arg_12193 d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    projective_reduction_family G AnalyticParametrization d ⊞₂ u = projective_reduction_family G h_arg_12193 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(projective_pairing_bound_1 h hG (hB.trans (absolute_value_bound_mono hd)) (prime_component_condition.mono hu hd)).2,
      (projective_pairing_bound_1 h hG (hB'.trans (absolute_value_bound_mono hd)) (prime_component_condition.mono hu' hd)).2, ih]

theorem pairing_eq_sqrt_comparison (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) :
    dist (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d) = √(subspace_comparison AnalyticParametrization h_arg_12193) := by
  have h1 := (bilinear_form_eq_intersection_formula h hG hB hB').1
  have h2 := (bilinear_form_eq_intersection_formula h hG hB hB).1
  have h3 := (bilinear_form_eq_intersection_formula h hG hB' hB').1
  rw [Ari_102.MetricCone.pairing_self_eq_norm_sq, inf_idem] at h2 h3
  rw [matrix_family_bilinear_form] at h1
  have e : dist (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d) ^ 2 = subspace_comparison AnalyticParametrization h_arg_12193 := by
    rw [subspace_comparison]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem subspace_comparison_nonneg_1 (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d) : 0 ≤ subspace_comparison AnalyticParametrization h_arg_12193 := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : AnalyticParametrization ⊓ h_arg_12193 ≤ AnalyticParametrization))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : AnalyticParametrization ⊓ h_arg_12193 ≤ h_arg_12193))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem reduction_family_degree (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d₀) = d₀ * (j * det_scaled_evaluations_eq_smul η) := by
  rw [← residue_set_bot h hG, projective_reduction_pairing_bound_1 h hG bot_le (residue_condition_of_parametrization_bound h hG hB) hd, (bilinear_form_eq_intersection_formula h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem bilinear_lifting_estimate (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d₀ ⊞₂ projective_reduction_family G h_arg_12193 d₀) =
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d₀) + matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G h_arg_12193 d₀) := by
  rw [← residue_set_bot h hG, projective_reduction_pairing_bound_1 h hG bot_le (prime_component_condition.box (residue_condition_of_parametrization_bound h hG hB) (residue_condition_of_parametrization_bound h hG hB')) hd,
    projective_reduction_pairing_bound_1 h hG bot_le (residue_condition_of_parametrization_bound h hG hB) hd, projective_reduction_pairing_bound_1 h hG bot_le (residue_condition_of_parametrization_bound h hG hB') hd, residue_set_bot h hG]
  exact lifting_pairing_bound h hG hB hB'

theorem exists_compatible_lifting (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (geometric_reduction_of_scalar_tower : AnalyticParametrization ⊓ h_arg_12193 = ⊥)
    (hd : d₀ ≤ d) : projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀ = projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ lifting_coefficient_condition G d ∧
    matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀) =
      matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G AnalyticParametrization d) + matrix_family_bilinear_form (lifting_coefficient_condition G d) (projective_reduction_family G h_arg_12193 d₀) := by
  have one : projective_reduction_family G AnalyticParametrization d ⊞₂ projective_reduction_family G h_arg_12193 d₀ = projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀ ⊞₂ lifting_coefficient_condition G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(bilinear_form_eq_intersection_formula h hG hB hB').2, geometric_reduction_of_scalar_tower, residue_set_bot h hG]
    | succ d hd ih =>
      rw [← residue_set_bot h hG] at ih ⊢
      rw [(projective_pairing_bound_1 h hG (hB.trans (absolute_value_bound_mono hd)) (prime_component_condition.mono (residue_condition_of_parametrization_bound h hG hB') hd)).2, ih,
        binary_sum_comm (projective_reduction_family G (AnalyticParametrization ⊔ h_arg_12193) d₀) (projective_reduction_family G ⊥ (d + 1)),
        (projective_pairing_bound_1 h hG bot_le (prime_component_condition.mono (residue_condition_of_parametrization_bound h hG (sup_le hB hB')) hd)).2,
        binary_sum_comm (projective_reduction_family G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, matrix_family_bilinear_form x (x ⊞₂ y) = isi_100 x ^ 2 + matrix_family_bilinear_form x y := fun x y => by
    rw [matrix_family_bilinear_form, dist_add_right_1, norm_add_sq_1]; ring
  rw [one, binary_sum_comm, bs, ← Ari_102.MetricCone.pairing_self_eq_norm_sq, ← residue_set_bot h hG,
    (bilinear_form_eq_intersection_formula h hG bot_le bot_le).1, (bilinear_form_eq_intersection_formula h hG bot_le (hB.trans (absolute_value_bound_mono hd))).1, residue_set_bot h hG,
    reduction_family_degree h hG (sup_le hB hB') hd, reduction_family_degree h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem generated_function_algebra_one (d : ℕ) : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d := PrimeMeasureTheory_1.exists_bounded_weight_map d

theorem fiber_add_reduction_eq_zero (d₀ : ℕ) : fiber_measure_element D η l (1 : fib_100 p j) d₀ ⊞₂ reduction_coefficient G d₀ = 0 :=
  (binary_sum_comm _ _).trans (compatible_of_generated_action h hG (PrimeMeasureTheory_1.exists_bounded_weight_map d₀)).1

theorem weighted_matrix_of_scale_le (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    Mri_100.weighted_witt_matrix_condition (reduction_coefficient G d₀) (fiber_measure_element D η l (1 : fib_100 p j) d₀) (projective_reduction_family G AnalyticParametrization d) :=
  (compatible_of_generated_action h hG (PrimeMeasureTheory_1.exists_bounded_weight_map d₀)).2.2.2.1 AnalyticParametrization d hB hd

theorem homogeneous_elimination_of_le (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    MetricCone.HomogeneousEliminationData (fiber_measure_element D η l (1 : fib_100 p j) d₀) (reduction_coefficient G d₀) (projective_reduction_family G AnalyticParametrization d) :=
  ((compatible_of_generated_action h hG (PrimeMeasureTheory_1.exists_bounded_weight_map d₀)).1.weighted_condition_iff_elimination.1 (weighted_matrix_of_scale_le h hG hB hd)).symm

theorem reduction_pairing_stable (hB : AnalyticParametrization ≤ period_map_absolute_value_bound p d₀) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d₀ ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d₀) =
      matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d₀) + matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (fiber_measure_element D η l (1 : fib_100 p j) d₀) :=
  (compatible_of_generated_action h hG (PrimeMeasureTheory_1.exists_bounded_weight_map d₀)).1.symm.pairing_box_add_of_opposite (weighted_matrix_of_scale_le h hG hB' le_rfl).symm
    (weighted_matrix_of_scale_le h hG hB hd).symm

theorem pairing_add_fiber_eq_zero (hB : AnalyticParametrization ≤ h_arg_12193) (hB' : h_arg_12193 ≤ period_map_absolute_value_bound p d₀) (hd : d₀ ≤ d) :
    matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (projective_reduction_family G h_arg_12193 d₀ ⊞₂ fiber_measure_element D η l (1 : fib_100 p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (fiber_measure_element D η l (1 : fib_100 p j) d₀) + matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization d) (reduction_coefficient G d₀) = 0 :=
    homogeneous_elimination_of_le h hG hB₀ hd
  rw [reduction_pairing_stable h hG hB₀ hB' hd, projective_reduction_pairing_bound_1 h hG hB₀ (residue_condition_of_parametrization_bound h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, reduction_coefficient, projective_reduction_pairing_bound_1 h hG hB₀ (residue_condition_of_parametrization_bound h hG le_rfl) hd,
    (bilinear_form_eq_intersection_formula h hG hB₀ hB').1, (bilinear_form_eq_intersection_formula h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.LocalPrimeMeasures_1
