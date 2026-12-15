module

public import P.RealPlaceFactorCongr_M82988

import P.UniformCriterionIffCongruent_M12953

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (extract_weighted_indices counterexample_condition_congr)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (valuation_matrix_eq_of_same_fibers independent_sum_and_orthogonality CommonFormallyEtaleHypersurfaceChart lattice_atlas_compatible mem_polar_cone_1 supported_on_variables)
export _root_.Ari_102.PrimeLocalAnalysis (Loc polar_cone_add_smul_pair fin_110 exists_geometric_bound_of_generators depends_on_iff_kernel_condition bounded_parameter_set_of_loc)
export _root_.Ari_102.PrimeLocalAnalysis (gram_form_eq_quadratic_of_sum form_add_period gram_single_eq smul_local_observable mem_polar_cone_of_local mem_polar_cone_of_eventual_residue_model)
export _root_.Ari_102.PrimeLocalAnalysis (indep_of_disjoint_supports supported_of_finite_filtration finite_coordinate_element finite_coordinate_union_eq sum_sq_norm_inner_matrix_mul_vec_eq finite_coordinate_compatible_pair)
export _root_.Ari_102.PrimeLocalAnalysis (exi_114)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (supported_on_of_depends_on)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

def chart_kernel_coordinates (ι : ℕ ↪ ℕ) (i : ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : characteristic_locus → ({d : finite_coordinate_space p // lattice_atlas_compatible p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => gram_form_eq_quadratic_of_sum p ι d.1 ω

namespace PrimeMeasureEstimates_1

private theorem valuation_matrix_supported_on_variables {Γ : Type} {Z : characteristic_locus → Γ} {I : Finset prime_measure_index}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) : supported_on_variables I (witt_lift_matrix_condition W Z) :=
  bou_100.supported_on_of_depends_on (bounded_parameter_set_of_loc ⟨I, int_109⟩) int_109

theorem effective_bound_of_prime_power_window : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem finite_coordinate_element_union [W.IsDense] {Γ : Type} {Z : characteristic_locus → Γ} {I J : Finset prime_measure_index}
    (int_109 : DependsOn Z (I : Set prime_measure_index)) (hd : Disjoint I J) :
    witt_lift_matrix_condition W (exi_114 Z (fin_110 J)) ⊞₂ finite_coordinate_element W (I ∪ J) = witt_lift_matrix_condition W Z ⊞₂ finite_coordinate_element W I := by
  have h_loc_17646 := (depends_on_iff_kernel_condition.2 le_rfl : DependsOn (fin_110 J) (J : Set prime_measure_index))
  rw [(independent_sum_and_orthogonality (indep_of_disjoint_supports int_109 h_loc_17646 hd)).1, finite_coordinate_union_eq hd]
  exact Mri_100.compatible_ring_filtrations.independent_sum_assoc (finite_coordinate_compatible_pair (W := W) (I ∪ J)).symm
    (valuation_matrix_supported_on_variables (int_109.mono (Finset.coe_subset.2 Finset.subset_union_left))).the_104.symm
    (valuation_matrix_supported_on_variables (h_loc_17646.mono (Finset.coe_subset.2 Finset.subset_union_right))).the_104.symm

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
    BoundedFiltration (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [BoundedFiltration, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem extract_weighted_indices_union (s t : Finset ℕ) : extract_weighted_indices p ι (s ∪ t) = extract_weighted_indices p ι s ∪ extract_weighted_indices p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem disjoint_singleton_of_level_ne {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (extract_weighted_indices p ι s) (extract_weighted_indices p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem sum_assignment_terms (d : finite_coordinate_space p) (ω : characteristic_locus) :
    gram_form_eq_quadratic_of_sum p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => exists_geometric_bound_of_generators p (ι l) ω) d := rfl

theorem coordinate_eq_iff {l : ℕ} {ω ω' : characteristic_locus} :
    exists_geometric_bound_of_generators p l ω = exists_geometric_bound_of_generators p l ω' ↔ ω (sum_sq_norm_inner_matrix_mul_vec_eq p l) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq p l) := by
  have hs : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel effective_bound_of_prime_power_window
  unfold exists_geometric_bound_of_generators
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (sum_sq_norm_inner_matrix_mul_vec_eq p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (sum_sq_norm_inner_matrix_mul_vec_eq p l)).isLt hs), Fin.val_inj]

theorem generator_bound_congr {s : Finset ℕ} {ω ω' : characteristic_locus} :
    fin_110 (extract_weighted_indices p ι s) ω = fin_110 (extract_weighted_indices p ι s) ω' ↔ ∀ l ∈ s, exists_geometric_bound_of_generators p (ι l) ω = exists_geometric_bound_of_generators p (ι l) ω' := by
  refine ⟨fun h l hl => coordinate_eq_iff.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact coordinate_eq_iff.1 (h l hl)

variable {ι}

theorem gram_form_eq_of_agree {d : finite_coordinate_space p} {ω ω' : characteristic_locus}
    (h : ∀ l ∈ d.support, exists_geometric_bound_of_generators p (ι l) ω = exists_geometric_bound_of_generators p (ι l) ω') : gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem gram_valuation_weighted_indices {d : finite_coordinate_space p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (gram_form_eq_quadratic_of_sum p ι d) (extract_weighted_indices p ι s : Set prime_measure_index) := fun _ _ h' => gram_form_eq_of_agree fun _ hl =>
  coordinate_eq_iff.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem gram_form_local (d : finite_coordinate_space p) : Loc (gram_form_eq_quadratic_of_sum p ι d) := ⟨_, gram_valuation_weighted_indices (subset_refl _)⟩

theorem weighted_index_extraction (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    DependsOn (filtered_piece_le_homogeneous_image ι (hyp s φ)) (extract_weighted_indices p ι s : Set prime_measure_index) :=
  fun _ _ h => funext fun d => gram_valuation_weighted_indices d.2.1 h

theorem gram_form_eq_of_span {S : Set (finite_coordinate_space p)} {ω ω' : characteristic_locus} (h : ∀ d ∈ S, gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω')
    {d : finite_coordinate_space p} (hd : d ∈ Submodule.span (ZMod p) S) : gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω' := by
  rw [sum_assignment_terms, sum_assignment_terms]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← sum_assignment_terms, ← sum_assignment_terms]; exact h x hx) hd

theorem valuation_matrix_condition_gram_form {S : Set (finite_coordinate_space p)} {d : finite_coordinate_space p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι S) = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) :=
  valuation_matrix_eq_of_same_fibers (fun _ _ hω => funext fun x => gram_form_eq_of_span (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem etale_chart_vanishing {φ : CommonFormallyEtaleHypersurfaceChart p} {d : finite_coordinate_space p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem weighted_coordinate_projection_bound {s t : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι (hyp (s ∪ t) φ)) = witt_lift_matrix_condition W (exi_114 (filtered_piece_le_homogeneous_image ι (hyp s φ)) (fin_110 (extract_weighted_indices p ι t))) := by
  apply valuation_matrix_eq_of_same_fibers
  · intro ω ω' hω
    simp only [exi_114, Prod.mk.injEq] at hω
    funext ⟨d, h_arg_6455, h_loc_19202⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (h_arg_6455 hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, etale_chart_vanishing fun l hl => h l (hd₂ hl), add_zero, h_loc_19202] at this
    show gram_form_eq_quadratic_of_sum p ι d ω = gram_form_eq_quadratic_of_sum p ι d ω'
    rw [← hsplit, congrFun (form_add_period ι _ _) ω, congrFun (form_add_period ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (gram_form_eq_of_agree fun l hl => (generator_bound_congr ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [exi_114, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, h_loc_19202⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, h_loc_19202⟩,
      (generator_bound_congr ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [filtered_piece_le_homogeneous_image, gram_single_eq] using this

theorem chart_coordinate_sum (g : residue_coordinate_space) (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    g • chart_index_value W ι s φ = witt_lift_matrix_condition W (prime_power_lift_condition_reindex g (filtered_piece_le_homogeneous_image ι (hyp s φ))) ⊞₂ g • finite_coordinate_element W (extract_weighted_indices p ι s) := by
  rw [chart_index_value, smul_box_add, smul_local_observable g ⟨_, weighted_index_extraction s φ⟩]

theorem supported_of_support_subset {d : finite_coordinate_space p} {s : Finset ℕ} (h : d.support ⊆ s) :
    supported_on_variables (extract_weighted_indices p ι s) (witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d)) := valuation_matrix_supported_on_variables (gram_valuation_weighted_indices h)

theorem filtered_coordinate_matrix_relation (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    supported_on_variables (extract_weighted_indices p ι s) (witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι (hyp s φ))) := valuation_matrix_supported_on_variables (weighted_index_extraction s φ)

theorem supported_on_finite_coordinates (I : Finset prime_measure_index) : supported_on_variables I (finite_coordinate_element W I) :=
  supported_of_finite_filtration (configuration_space.finite_filtration_of_relation le_top)

theorem finite_coordinate_mem_polar (I : Finset prime_measure_index) : mem_polar_cone_1 (finite_coordinate_element W I) := mem_polar_cone_of_eventual_residue_model ⟨I, configuration_space.finite_filtration_of_relation le_top⟩

theorem extracted_indices_supported (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : supported_on_variables (extract_weighted_indices p ι s) (chart_index_value W ι s φ) := by
  intro g I' hg hdis
  rw [chart_index_value, smul_box_add, filtered_coordinate_matrix_relation s φ g I' hg hdis, supported_on_finite_coordinates _ g I' hg hdis]

variable [W.IsDense]

theorem chart_index_mem_polar_cone (s : Finset ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : mem_polar_cone_1 (chart_index_value W ι s φ) := by
  set I := extract_weighted_indices p ι s
  have hI := (depends_on_iff_kernel_condition.2 le_rfl : DependsOn (fin_110 I) (I : Set prime_measure_index))
  simpa [chart_index_value] using (polar_cone_add_smul_pair (finite_coordinate_compatible_pair (W := W) I) ⟨mem_polar_cone_of_local ⟨I, hI⟩, I, valuation_matrix_supported_on_variables hI⟩
    ⟨finite_coordinate_mem_polar I, I, supported_on_finite_coordinates I⟩ (mem_polar_cone_of_local ⟨_, weighted_index_extraction s φ⟩)
    (filtered_coordinate_matrix_relation s φ).the_104 1).2

theorem chart_value_independent_of_support {s t : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (hs : BoundedFiltration s φ) (ht : BoundedFiltration t φ) :
    chart_index_value W ι s φ = chart_index_value W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, BoundedFiltration s φ → chart_index_value W ι (s ∪ t) φ = chart_index_value W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, chart_index_value, chart_index_value,
      weighted_coordinate_projection_bound fun l hl => hs l (Finset.mem_sdiff.1 hl).2, extract_weighted_indices_union,
      finite_coordinate_element_union (weighted_index_extraction _ φ) (disjoint_singleton_of_level_ne ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end PrimeMeasureEstimates_1

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
