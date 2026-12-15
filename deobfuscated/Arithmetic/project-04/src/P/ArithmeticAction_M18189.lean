module

public import P.FilteredPieceLeHomogeneousImage_M33476

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
namespace PrimeMeasureEstimates_1
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {ι : ℕ ↪ ℕ}

theorem BoundedFiltration.mono {s t : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) (hst : s ⊆ t) : BoundedFiltration t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem eventually_bounded_filtration {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : ∀ᶠ n in atTop, BoundedFiltration (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => bounded_range_iff_tail_zero.2
theorem BoundedFiltration.etale_of_bounded_filtration {s : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) (h₀ : φ ≠ 0) : etale_chart_condition p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem coordinate_functional_bounded (l : ℕ) : BoundedFiltration {l} (indexed_coordinate_functional p l) := fun m hm => by
  simp [indexed_coordinate_functional, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def chart_coordinate_element (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : W.M.F :=
  chart_index_value W ι (Finset.range (sInf {n | BoundedFiltration (Finset.range n) φ})) φ
theorem chart_coordinate_eq_index_value [W.IsDense] {s : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) : chart_coordinate_element W ι φ = chart_index_value W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact chart_value_independent_of_support (Nat.sInf_mem (s := {n | BoundedFiltration (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem coordinate_functional_eq_singleton [W.IsDense] (l : ℕ) : chart_coordinate_element W ι (indexed_coordinate_functional p l) = finite_coordinate_element W (extract_weighted_indices p ι {l}) := by
  rw [chart_coordinate_eq_index_value (coordinate_functional_bounded l), chart_index_value, valuation_matrix_condition_gram_form (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    valuation_matrix_eq_of_same_fibers (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, valuation_matrix_const, zero_box_add_1]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem singleton_projection_condition (l : ℕ) : witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι (e p l)) = witt_lift_matrix_condition W (fin_110 (extract_weighted_indices p ι {l})) := by
  rw [e, gram_single_eq]
  exact valuation_matrix_eq_of_same_fibers (fun _ _ h => (generator_bound_congr ι).1 h l (by simp)) fun _ _ h => (generator_bound_congr ι).2 (by simpa using h)

def exists_polynomial_lift_with_support (ι : ℕ ↪ ℕ) : residue_linear_subgroup p →* residue_coordinate_space :=
  (lie_representation_of_adjoint_generation p ι).comp (Subgroup.inclusion (show residue_linear_subgroup p ≤ finitary_linear_group (ZMod p) from fun _ h => h))
theorem gram_form_equivariant (g : residue_linear_subgroup p) (d : finite_coordinate_space p) : prime_power_lift_condition_reindex (exists_polynomial_lift_with_support ι g) (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι (g.1 d) :=
  residue_coordinate_equivariance ι effective_bound_of_prime_power_window ⟨g.1, g.2⟩ d
def arithmeticAction_1 (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) : AdmissibleSubobjectAction (residue_linear_subgroup p) W.M where
  hom := (W.act.exi_108 (exists_polynomial_lift_with_support ι)).hom
  one := (W.act.exi_108 (exists_polynomial_lift_with_support ι)).one
  mul := (W.act.exi_108 (exists_polynomial_lift_with_support ι)).mul
  eta_100 g := W.ratio_multiplier_eq (exists_polynomial_lift_with_support ι g)
theorem residue_action_eq_smul (g : residue_linear_subgroup p) (y : W.M.F) : (arithmeticAction_1 W ι).adjoint_sub_eq_smul_imaginary_unit g y = exists_polynomial_lift_with_support ι g • y := rfl

theorem lattice_compatible_of_group_action {g : finitary_linear_group (ZMod p)} {n : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g n) {d : finite_coordinate_space p} (hd : lattice_atlas_compatible p n d) : lattice_atlas_compatible p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem chart_coordinate_equivariant [W.IsDense] (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    exists_polynomial_lift_with_support ι g • chart_coordinate_element W ι φ = chart_coordinate_element W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((eventually_bounded_filtration hφ).and
    ((finitary_linear_group.eventually_finitary_condition ⟨g.1, g.2⟩).and (finitary_linear_group.eventually_finitary_condition ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : BoundedFiltration (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := bounded_range_iff_tail_zero.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (bounded_range_iff_tail_zero.1 hn l hl)
  rw [chart_coordinate_eq_index_value hn, chart_coordinate_eq_index_value hn', chart_coordinate_sum, chart_index_value,
    renaming_fixes_coordinate_element (g := exists_polynomial_lift_with_support ι g) (I := extract_weighted_indices p ι (Finset.range n)) (renaming_of_generated_algebra ι effective_bound_of_prime_power_window hg)]
  have val : ∀ ω d, prime_power_lift_condition_reindex (exists_polynomial_lift_with_support ι g) (filtered_piece_le_homogeneous_image ι (hyp (Finset.range n) φ)) ω d = gram_form_eq_quadratic_of_sum p ι (g.1 d) ω :=
    fun ω d => congrFun (gram_form_equivariant g d.1) ω
  refine congrArg (· ⊞₂ _) (valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, lattice_compatible_of_group_action hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, lattice_compatible_of_group_action hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem chart_coordinate_smul_1 {c : ZMod p} (hc : c ≠ 0) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_coordinate_element W ι (c • φ) = chart_coordinate_element W ι φ := by
  have exists_computable_growth_exponent : ∀ s, BoundedFiltration s (c • φ) ↔ BoundedFiltration s φ := fun s => by simp [BoundedFiltration, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [chart_coordinate_element, exists_computable_growth_exponent]
  rw [chart_index_value, ker, chart_index_value]

theorem uniformization_slice {d : finite_coordinate_space p} (hd : d ≠ 0) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum p ι d) :=
  (joint_iff_marginals_and_independence.1 (uniformization_of_linear_independent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem uniformization_of_pair_transform {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d']) :
    siegel_uniformization_1 (exi_114 (gram_form_eq_quadratic_of_sum p ι d) (gram_form_eq_quadratic_of_sum p ι d')) :=
  (uniformization_of_linear_independent ι _ h).comp (uniform_fibers_of_equiv (finTwoArrowEquiv _))
theorem linear_independent_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem valuation_condition_nonzero_smul {c : ZMod p} (hc : c ≠ 0) (E : characteristic_locus → ZMod p) : witt_lift_matrix_condition W (fun ω => c * E ω) = witt_lift_matrix_condition W E :=
  valuation_matrix_eq_of_same_fibers (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem valuation_condition_of_linear_independent {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d']) :
    witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι (d + d')) ⊞₂ witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d') = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) ⊞₂ witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d') := by
  rw [form_add_period]
  exact valuation_matrix_le_self _ _ (uniformization_of_pair_transform h)

variable [W.IsDense]
theorem chart_coordinate_eq_matrix_value {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : BoundedFiltration {0, 1} φ) {d : finite_coordinate_space p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    chart_coordinate_element W ι φ = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι {0, 1}) := by
  rw [chart_coordinate_eq_index_value hφ, chart_index_value, valuation_matrix_condition_gram_form hd]
  rintro d' ⟨sub, ker⟩
  have energy_gap_le_perturbed_norm_sq : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [energy_gap_le_perturbed_norm_sq] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem chart_coordinate_add_1 : chart_coordinate_element W ι (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) ⊞₂ chart_coordinate_element W ι (indexed_coordinate_functional p 1) =
    chart_coordinate_element W ι (indexed_coordinate_functional p 0) ⊞₂ chart_coordinate_element W ι (indexed_coordinate_functional p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : BoundedFiltration {0, 1} (indexed_coordinate_functional p 0) := (coordinate_functional_bounded 0).mono (by simp)
  have w₁ : BoundedFiltration {0, 1} (indexed_coordinate_functional p 1) := (coordinate_functional_bounded 1).mono (by simp)
  have w₂ : BoundedFiltration {0, 1} (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have adj_100 := finite_coordinate_compatible_pair (W := W) (extract_weighted_indices p ι {0, 1})
  have compatible_pair_of_eval_ne_zero := (binary_sum_comm _ _).trans adj_100
  have par : ∀ {d : finite_coordinate_space p}, d.support ⊆ {0, 1} → MetricCone.HomogeneousEliminationData _ _ (witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d)) := fun hd =>
    HomogeneousEliminationData.symm ((adj_100.filtration_split_iff _).1 (supported_of_support_subset hd).the_104)
  have exists_equal_valuation_of_sum_eq_zero : ∀ {d d' : finite_coordinate_space p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι {0, 1})) ⊞₂ (witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d') ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι {0, 1})) =
      witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) ⊞₂ witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d') ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι {0, 1}) ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι {0, 1}) :=
    fun hd hd' => by
      rw [← HomogeneousEliminationData.indep_pair_reassoc compatible_pair_of_eval_ne_zero (HomogeneousEliminationData.box compatible_pair_of_eval_ne_zero (par hd) (elimination_data_of_sum_eq_zero compatible_pair_of_eval_ne_zero)) (par hd'), binary_sum_comm _ (witt_lift_matrix_condition W _),
        ← HomogeneousEliminationData.indep_pair_reassoc compatible_pair_of_eval_ne_zero (par hd') (par hd), binary_sum_comm (witt_lift_matrix_condition W _) (witt_lift_matrix_condition W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [chart_coordinate_eq_matrix_value w₂ ⟨s₂, by simp [e, indexed_coordinate_functional]⟩, chart_coordinate_eq_matrix_value w₁ ⟨s₀, by simp [e, indexed_coordinate_functional]⟩,
    chart_coordinate_eq_matrix_value w₀ ⟨s₁, by simp [e, indexed_coordinate_functional]⟩, exists_equal_valuation_of_sum_eq_zero s₂ s₀, exists_equal_valuation_of_sum_eq_zero s₁ s₀, valuation_condition_of_linear_independent indep, ← neg_one_smul (ZMod p) (e p 1),
    gram_form_smul, valuation_condition_nonzero_smul (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, indexed_coordinate_functional] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, indexed_coordinate_functional] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, indexed_coordinate_functional] using h)]
      module⟩

def exists_marked_curve_family (W : prime_measure_space_2 p) [W.IsDense] (ι : ℕ ↪ ℕ) : EquivariantVectorCovectorFamily (arithmeticAction_1 W ι) where
  F d := witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d)
  H := chart_coordinate_element W ι
  equivariant_on_nonzero g d _ := by rw [residue_action_eq_smul, smul_local_observable _ (gram_form_local d), gram_form_equivariant]
  dual_equivariant g _ hφ := chart_coordinate_equivariant g hφ
  map_smul_of_ne_zero c d hc := by rw [gram_form_smul, valuation_condition_nonzero_smul hc]
  h_smul _ φ hc := chart_coordinate_smul_1 hc φ
  mean := (mem_polar_cone_of_local (gram_form_local _)).mul_volume_ball_le_lintegral_of_circle_average
  adj_100 := by
    rw [singleton_projection_condition, coordinate_functional_eq_singleton]
    exact finite_coordinate_compatible_pair _
  residue_eq := (independent_sum_and_orthogonality (uniform_pair_iff.1 (uniformization_of_pair_transform linear_independent_pair)).2.2).2
  prime_measure_compatibility := by
    rw [coordinate_functional_eq_singleton]
    exact bilinear_eq_zero_of_disjoint_support (disjoint_singleton_of_level_ne ι (by simp)) (mem_polar_cone_of_local (gram_form_local _))
      (supported_of_support_subset Finsupp.support_single_subset) (supported_on_finite_coordinates _)
  residue_identity := by
    rw [coordinate_functional_eq_singleton, coordinate_functional_eq_singleton]
    exact bilinear_eq_zero_of_disjoint_support (disjoint_singleton_of_level_ne ι (by simp)) (finite_coordinate_mem_polar _) (supported_on_finite_coordinates _) (supported_on_finite_coordinates _)
  add_independent_shear_invariant := valuation_condition_of_linear_independent linear_independent_pair
  index_injectivity := chart_coordinate_add_1
end PrimeMeasureEstimates_1

end Ari_102.PrimeLocalAnalysis
