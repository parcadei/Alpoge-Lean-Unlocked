module

public import P.InvFunApplyProjectiveLift_M51185
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

def chart_kernel_coordinates (ι : ℕ ↪ ℕ) (i : ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : characteristic_locus → ({d : finite_coordinate_space p // lattice_atlas_compatible p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => gram_form_eq_quadratic_of_sum p ι d.1 ω

namespace PrimeMeasureEstimates_1
theorem effective_bound_of_prime_power_window : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem finite_coordinate_element_union [W.IsDense] {Γ : Type} {Z : characteristic_locus → Γ} {I J : Finset prime_measure_index} (int_109 : DependsOn Z (I : Set prime_measure_index))
    (hd : Disjoint I J) : witt_lift_matrix_condition W (exi_114 Z (fin_110 J)) ⊞₂ finite_coordinate_element W (I ∪ J) = witt_lift_matrix_condition W Z ⊞₂ finite_coordinate_element W I := by
  have blo_104 : DependsOn (fin_110 J) (J : Set prime_measure_index) := depends_on_iff_kernel_condition.2 le_rfl
  have adj_100 := finite_coordinate_compatible_pair (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, supported_on_variables (I ∪ J) y → MetricCone.HomogeneousEliminationData (finite_coordinate_element W (I ∪ J)) (witt_lift_matrix_condition W (fin_110 (I ∪ J))) y := fun hy =>
    HomogeneousEliminationData.symm ((adj_100.filtration_split_iff _).1 hy.the_104)
  rw [(independent_sum_and_orthogonality (indep_of_disjoint_supports int_109 blo_104 hd)).1, finite_coordinate_union_eq hd]
  exact HomogeneousEliminationData.indep_pair_reassoc ((binary_sum_comm _ _).trans adj_100)
    (par (((bounded_parameter_set_of_loc ⟨I, int_109⟩).supported_on_of_depends_on int_109).mono Finset.subset_union_left))
    (par (((bounded_parameter_set_of_loc ⟨J, blo_104⟩).supported_on_of_depends_on blo_104).mono Finset.subset_union_right))

theorem renaming_fixes_coordinate_element {g : residue_coordinate_space} {I : Finset prime_measure_index} (hg : Renaming g.1 I) : g • finite_coordinate_element W I = finite_coordinate_element W I :=
  (FilteredNilpotentGenerators.counterexample_condition_congr (B := ⟨g, I⟩) (B' := FilteredNilpotentGenerators.extract_weighted_indices I) hg.move_prefix_image.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def extract_weighted_indices (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset prime_measure_index := s.image fun l => sum_sq_norm_inner_matrix_mul_vec_eq p (ι l)
def filtered_piece_le_homogeneous_image (S : Set (finite_coordinate_space p)) : characteristic_locus → (S → ZMod p) := fun ω d => gram_form_eq_quadratic_of_sum p ι d.1 ω
def hyp (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : Set (finite_coordinate_space p) := {d | d.support ⊆ s ∧ φ d = 0}
def BoundedFiltration (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def chart_index_value (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : W.M.F :=
  witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι (hyp s φ)) ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι s)

theorem bounded_range_iff_tail_zero {i : ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} :
    BoundedFiltration (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [BoundedFiltration]

omit [Fact p.Prime] in
theorem extract_weighted_indices_union (s t : Finset ℕ) : extract_weighted_indices p ι (s ∪ t) = extract_weighted_indices p ι s ∪ extract_weighted_indices p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem disjoint_singleton_of_level_ne {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (extract_weighted_indices p ι s) (extract_weighted_indices p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem sum_assignment_terms (d : finite_coordinate_space p) (ω : characteristic_locus) :
    gram_form_eq_quadratic_of_sum p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => exists_geometric_bound_of_generators p (ι l) ω) d := rfl
theorem coordinate_eq_iff {l : ℕ} {ω ω' : characteristic_locus} : exists_geometric_bound_of_generators p l ω = exists_geometric_bound_of_generators p l ω' ↔ ω (sum_sq_norm_inner_matrix_mul_vec_eq p l) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq p l) := by
  have h : Setoid.ker (exists_geometric_bound_of_generators p l) = exists_integral_tuple_of_valuation_bound {sum_sq_norm_inner_matrix_mul_vec_eq p l} := factorial_exp_bound_spec effective_bound_of_prime_power_window l
  simpa [coefficient_order_condition.invariant_pair_approximation_iff] using Setoid.ext_iff.1 h ω ω'
theorem generator_bound_congr {s : Finset ℕ} {ω ω' : characteristic_locus} :
    fin_110 (extract_weighted_indices p ι s) ω = fin_110 (extract_weighted_indices p ι s) ω' ↔ ∀ l ∈ s, exists_geometric_bound_of_generators p (ι l) ω = exists_geometric_bound_of_generators p (ι l) ω' := by
  simp only [coordinate_eq_iff]
  exact coefficient_order_condition.invariant_pair_approximation_iff.trans Finset.forall_mem_image

variable {ι}
theorem gram_form_eq_of_agree {d : finite_coordinate_space p} {ω ω' : characteristic_locus} (h : ∀ l ∈ d.support, exists_geometric_bound_of_generators p (ι l) ω = exists_geometric_bound_of_generators p (ι l) ω') :
    gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem gram_valuation_weighted_indices {d : finite_coordinate_space p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (gram_form_eq_quadratic_of_sum p ι d) (extract_weighted_indices p ι s : Set prime_measure_index) := fun _ _ e => gram_form_eq_of_agree fun _ hl =>
  coordinate_eq_iff.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem gram_form_local (d : finite_coordinate_space p) : Loc (gram_form_eq_quadratic_of_sum p ι d) := ⟨_, gram_valuation_weighted_indices subset_rfl⟩
theorem weighted_index_extraction (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : DependsOn (filtered_piece_le_homogeneous_image ι (hyp s φ)) (extract_weighted_indices p ι s : Set prime_measure_index) :=
  fun _ _ e => funext fun d => gram_valuation_weighted_indices d.2.1 e
theorem gram_form_eq_of_span {S : Set (finite_coordinate_space p)} {ω ω' : characteristic_locus} (h : ∀ d ∈ S, gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω') {d : finite_coordinate_space p}
    (hd : d ∈ Submodule.span (ZMod p) S) : gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω' := by
  simp only [sum_assignment_terms] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem valuation_matrix_condition_gram_form {S : Set (finite_coordinate_space p)} {d : finite_coordinate_space p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι S) = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) :=
  valuation_matrix_eq_of_same_fibers (fun _ _ e => funext fun d' => gram_form_eq_of_span (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem etale_chart_vanishing {φ : CommonFormallyEtaleHypersurfaceChart p} {d : finite_coordinate_space p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem weighted_coordinate_projection_bound {s t : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι (hyp (s ∪ t) φ)) = witt_lift_matrix_condition W (exi_114 (filtered_piece_le_homogeneous_image ι (hyp s φ)) (fin_110 (extract_weighted_indices p ι t))) := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have nonproportional_of_distinct_unit_residues : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have mab_100 : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, etale_chart_vanishing fun l hl => h l (nonproportional_of_distinct_unit_residues l hl), add_zero] at ker
    change gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω'
    rw [← sum, form_add_period]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, mab_100⟩)
      (gram_form_eq_of_agree fun l hl => (generator_bound_congr ι).1 (congrArg Prod.snd e) l (nonproportional_of_distinct_unit_residues l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (generator_bound_congr ι).2 fun l hl => ?_
    rw [← gram_single_eq]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem chart_coordinate_sum (g : residue_coordinate_space) (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    g • chart_index_value W ι s φ = witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (filtered_piece_le_homogeneous_image ι (hyp s φ))) ⊞₂ g • finite_coordinate_element W (extract_weighted_indices p ι s) := by
  rw [chart_index_value, smul_box_add, smul_local_observable g ⟨_, weighted_index_extraction s φ⟩]
theorem supported_of_support_subset {d : finite_coordinate_space p} {s : Finset ℕ} (h : d.support ⊆ s) : supported_on_variables (extract_weighted_indices p ι s) (witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d)) :=
  (bounded_parameter_set_of_loc (gram_form_local d)).supported_on_of_depends_on (gram_valuation_weighted_indices h)
theorem filtered_coordinate_matrix_relation (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : supported_on_variables (extract_weighted_indices p ι s) (witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι (hyp s φ))) :=
  (bounded_parameter_set_of_loc ⟨_, weighted_index_extraction s φ⟩).supported_on_of_depends_on (weighted_index_extraction s φ)
theorem supported_on_finite_coordinates (I : Finset prime_measure_index) : supported_on_variables I (finite_coordinate_element W I) := supported_of_finite_filtration (configuration_space.finite_filtration_of_relation le_top)
theorem finite_coordinate_mem_polar (I : Finset prime_measure_index) : mem_polar_cone_1 (finite_coordinate_element W I) := mem_polar_cone_of_eventual_residue_model ⟨I, configuration_space.finite_filtration_of_relation le_top⟩
theorem extracted_indices_supported (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : supported_on_variables (extract_weighted_indices p ι s) (chart_index_value W ι s φ) :=
  (supported_box_cone_and_closed _).1.box _ (filtered_coordinate_matrix_relation s φ) _ (supported_on_finite_coordinates _)

variable [W.IsDense]
theorem chart_index_mem_polar_cone (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : mem_polar_cone_1 (chart_index_value W ι s φ) := by
  have top : DependsOn (fin_110 (extract_weighted_indices p ι s)) (extract_weighted_indices p ι s : Set prime_measure_index) := depends_on_iff_kernel_condition.2 le_rfl
  simpa [chart_index_value] using (polar_cone_add_smul_pair (finite_coordinate_compatible_pair (extract_weighted_indices p ι s)) ⟨mem_polar_cone_of_local ⟨_, top⟩, (bounded_parameter_set_of_loc ⟨_, top⟩).parameter_condition_of_loc ⟨_, top⟩⟩
    ⟨finite_coordinate_mem_polar _, _, supported_on_finite_coordinates _⟩ (mem_polar_cone_of_local ⟨_, weighted_index_extraction s φ⟩) (filtered_coordinate_matrix_relation s φ).the_104 1).2
theorem chart_value_independent_of_support {s t : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (hs : BoundedFiltration s φ) (ht : BoundedFiltration t φ) :
    chart_index_value W ι s φ = chart_index_value W ι t φ := by
  have scaled_span_pow_mul_mem : ∀ {s : Finset ℕ} (t : Finset ℕ), BoundedFiltration s φ → chart_index_value W ι (s ∪ t) φ = chart_index_value W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, chart_index_value, weighted_coordinate_projection_bound fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      extract_weighted_indices_union, finite_coordinate_element_union (weighted_index_extraction s φ) (disjoint_singleton_of_level_ne ι Finset.disjoint_sdiff), chart_index_value]
  rw [← scaled_span_pow_mul_mem t hs, ← scaled_span_pow_mul_mem s ht, Finset.union_comm]
end PrimeMeasureEstimates_1

end Ari_102.PrimeLocalAnalysis
