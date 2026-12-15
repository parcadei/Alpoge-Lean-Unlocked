module

public import P.FilteredPieceLeHomogeneousImage_M05274

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (AdmissibleSubobjectAction valuation_matrix_const etale_chart_condition residue_linear_subgroup finitary_linear_group H)
export _root_.Ari_102.PrimeLocalAnalysis (EquivariantVectorCovectorFamily bilinear_eq_zero_of_disjoint_support uniform_fibers_of_equiv indexed_coordinate_functional gram_form_smul linear_relation_space)
export _root_.Ari_102.PrimeLocalAnalysis (lie_representation_of_adjoint_generation residue_coordinate_equivariance renaming_of_generated_algebra uniformization_of_linear_independent uniform_pair_iff)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.finitary_linear_group
export _root_.Ari_102.PrimeLocalAnalysis.finitary_linear_group (GeneratedFunctionAlgebra eventually_finitary_condition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.finitary_linear_group
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (comp)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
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

namespace PrimeMeasureEstimates_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {ι : ℕ ↪ ℕ}

theorem BoundedFiltration.mono {s t : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) (hst : s ⊆ t) :
    BoundedFiltration t φ := fun l hl => h l fun hls => hl (hst hls)

theorem eventually_bounded_filtration {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) :
    ∀ᶠ n in atTop, BoundedFiltration (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem exists_range_bounded_filtration {s : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) :
    ∃ n, BoundedFiltration (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem BoundedFiltration.etale_of_bounded_filtration {s : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) (h₀ : φ ≠ 0) : etale_chart_condition p φ :=
  let ⟨n, hn⟩ := exists_range_bounded_filtration h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem coordinate_functional_bounded (l : ℕ) : BoundedFiltration {l} (indexed_coordinate_functional p l) := fun m hm => by
  simp_all [indexed_coordinate_functional]

def chart_coordinate_element (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : W.M.F :=
  chart_index_value W ι (Finset.range (sInf {n | BoundedFiltration (Finset.range n) φ})) φ

theorem chart_coordinate_eq_index_value [W.IsDense] {s : Finset ℕ} {φ : CommonFormallyEtaleHypersurfaceChart p} (h : BoundedFiltration s φ) :
    chart_coordinate_element W ι φ = chart_index_value W ι s φ := chart_value_independent_of_support (Nat.sInf_mem (exists_range_bounded_filtration h)) h

theorem coordinate_functional_eq_singleton [W.IsDense] (l : ℕ) : chart_coordinate_element W ι (indexed_coordinate_functional p l) = finite_coordinate_element W (extract_weighted_indices p ι {l}) := by
  have h0 : witt_lift_matrix_condition W (filtered_piece_le_homogeneous_image ι (hyp {l} (indexed_coordinate_functional p l))) = witt_lift_matrix_condition W (fun _ : characteristic_locus => ()) := by
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [indexed_coordinate_functional] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [filtered_piece_le_homogeneous_image, hd, gram_form_eq_quadratic_of_sum]
  rw [chart_coordinate_eq_index_value (coordinate_functional_bounded l), chart_index_value, h0, valuation_matrix_const, zero_box_add_1]

theorem singleton_projection_condition (l : ℕ) : witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι (e p l)) = witt_lift_matrix_condition W (fin_110 (extract_weighted_indices p ι {l})) := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) fun ω ω' h => (generator_bound_congr ι).2 fun m hm => ?_
  · simpa [e, gram_single_eq] using (generator_bound_congr ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, gram_single_eq] using h

def exists_polynomial_lift_with_support (ι : ℕ ↪ ℕ) : residue_linear_subgroup p →* residue_coordinate_space :=
  (lie_representation_of_adjoint_generation p ι).comp (Subgroup.inclusion (show residue_linear_subgroup p ≤ finitary_linear_group (ZMod p) from fun _ h => h))

theorem gram_form_equivariant (g : residue_linear_subgroup p) (d : finite_coordinate_space p) : prime_power_lift_condition_reindex (exists_polynomial_lift_with_support ι g) (gram_form_eq_quadratic_of_sum p ι d) = gram_form_eq_quadratic_of_sum p ι (g.1 d) :=
  residue_coordinate_equivariance ι effective_bound_of_prime_power_window _ d

def arithmeticAction_1 (W : prime_measure_space_2 p) (ι : ℕ ↪ ℕ) : AdmissibleSubobjectAction (residue_linear_subgroup p) W.M where
  hom := (W.act.exi_108 (exists_polynomial_lift_with_support ι)).hom
  one := (W.act.exi_108 (exists_polynomial_lift_with_support ι)).one
  mul := (W.act.exi_108 (exists_polynomial_lift_with_support ι)).mul
  eta_100 g := W.ratio_multiplier_eq (exists_polynomial_lift_with_support ι g)

theorem residue_action_eq_smul (g : residue_linear_subgroup p) (y : W.M.F) : (arithmeticAction_1 W ι).adjoint_sub_eq_smul_imaginary_unit g y = exists_polynomial_lift_with_support ι g • y := rfl

theorem lattice_compatible_of_group_action {g : finitary_linear_group (ZMod p)} {n : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g n) {d : finite_coordinate_space p} (hd : lattice_atlas_compatible p n d) :
    lattice_atlas_compatible p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem chart_coordinate_equivariant [W.IsDense] (g : residue_linear_subgroup p) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    exists_polynomial_lift_with_support ι g • chart_coordinate_element W ι φ = chart_coordinate_element W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show residue_linear_subgroup p ≤ finitary_linear_group (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((finitary_linear_group.eventually_finitary_condition (inc g)).and
    ((finitary_linear_group.eventually_finitary_condition (inc g⁻¹)).and (eventually_bounded_filtration hφ))).exists
  have hn' : BoundedFiltration (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [chart_coordinate_eq_index_value hn, chart_coordinate_eq_index_value hn', chart_coordinate_sum, chart_index_value,
    renaming_fixes_coordinate_element (g := exists_polynomial_lift_with_support ι g) (I := extract_weighted_indices p ι (Finset.range n)) (renaming_of_generated_algebra ι effective_bound_of_prime_power_window hg)]
  congr 1
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, lattice_compatible_of_group_action hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (gram_form_equivariant (ι := ι) g d.1)
    simp only [filtered_piece_le_homogeneous_image, prime_power_lift_condition_reindex, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, lattice_compatible_of_group_action hg' d.2.1, d.2.2⟩
    have e := congrFun (gram_form_equivariant (ι := ι) g (g.1.symm d.1))
    simp only [filtered_piece_le_homogeneous_image, prime_power_lift_condition_reindex, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem chart_coordinate_smul_1 {c : ZMod p} (hc : c ≠ 0) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_coordinate_element W ι (c • φ) = chart_coordinate_element W ι φ := by
  have hs : {n | BoundedFiltration (Finset.range n) (c • φ)} = {n | BoundedFiltration (Finset.range n) φ} := by
    ext n; simp [BoundedFiltration, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [chart_coordinate_element, chart_coordinate_element, hs, chart_index_value, chart_index_value, hh]

theorem uniformization_slice {d : finite_coordinate_space p} (hd : d ≠ 0) : siegel_uniformization_1 (gram_form_eq_quadratic_of_sum p ι d) :=
  siegel_uniformization_1.comp (uniformization_of_linear_independent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (uniform_fibers_of_equiv (Equiv.funUnique Unit _))

theorem uniformization_of_pair_transform {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d']) :
    siegel_uniformization_1 (exi_114 (gram_form_eq_quadratic_of_sum p ι d) (gram_form_eq_quadratic_of_sum p ι d')) :=
  siegel_uniformization_1.comp (uniformization_of_linear_independent ι ![d, d'] h) (uniform_fibers_of_equiv (finTwoArrowEquiv _))

theorem linear_independent_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem valuation_condition_nonzero_smul {c : ZMod p} (hc : c ≠ 0) (E : characteristic_locus → ZMod p) : witt_lift_matrix_condition W (fun ω => c * E ω) = witt_lift_matrix_condition W E :=
  valuation_matrix_eq_of_same_fibers (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem valuation_condition_of_linear_independent {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d']) :
    witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι (d + d')) ⊞₂ witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d') =
      witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) ⊞₂ witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (independent_sum_and_orthogonality (uniform_pair_iff.1 (uniformization_of_pair_transform (ι := ι) h')).2.2).1,
    ← (independent_sum_and_orthogonality (uniform_pair_iff.1 (uniformization_of_pair_transform (ι := ι) h)).2.2).1]
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [exi_114, Prod.mk.injEq, form_add_period] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem chart_coordinate_eq_matrix_value {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : BoundedFiltration {0, 1} φ) {d : finite_coordinate_space p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    chart_coordinate_element W ι φ = witt_lift_matrix_condition W (gram_form_eq_quadratic_of_sum p ι d) ⊞₂ finite_coordinate_element W (extract_weighted_indices p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have h_mem_1416 : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← h_mem_1416]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans h_mem_1416.symm⟩
  rw [chart_coordinate_eq_index_value hφ, chart_index_value, valuation_matrix_condition_gram_form hd hsub]

omit [W.IsDense] in
private theorem cone_sum_compatibility {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : MetricCone.HomogeneousEliminationData n n' x)
    (hy : MetricCone.HomogeneousEliminationData n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc h (hx.box h (elimination_data_of_sum_eq_zero h)) hy, binary_sum_comm (x ⊞₂ n) y,
    ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc h hy hx, binary_sum_comm y x]

theorem chart_coordinate_add_1 : chart_coordinate_element W ι (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) ⊞₂ chart_coordinate_element W ι (indexed_coordinate_functional p 1) =
    chart_coordinate_element W ι (indexed_coordinate_functional p 0) ⊞₂ chart_coordinate_element W ι (indexed_coordinate_functional p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have coordinate_row_pairing : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := chart_coordinate_eq_matrix_value (W := W) (ι := ι) (φ := indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [indexed_coordinate_functional, Ne.symm hl.1, Ne.symm hl.2]) ⟨coordinate_row_pairing, by simp [indexed_coordinate_functional, e]⟩ fun a b h => ⟨a, by
      simp [indexed_coordinate_functional, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := chart_coordinate_eq_matrix_value (W := W) (ι := ι) (d := e p 0) ((coordinate_functional_bounded 1).mono (by simp))
    ⟨s0, by simp [indexed_coordinate_functional, e]⟩ fun a b h => ⟨a, by simp [indexed_coordinate_functional, e] at h; simp [h]⟩
  have hC := chart_coordinate_eq_matrix_value (W := W) (ι := ι) (d := e p 1) ((coordinate_functional_bounded 0).mono (by simp))
    ⟨s1, by simp [indexed_coordinate_functional, e]⟩ fun a b h => ⟨b, by simp [indexed_coordinate_functional, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 linear_independent_pair
  have adj_100 := finite_coordinate_compatible_pair (W := W) (extract_weighted_indices p ι {0, 1})
  have h := (binary_sum_comm _ _).trans adj_100
  have par := fun {y : W.M.F} (hy : supported_on_variables (extract_weighted_indices p ι {0, 1}) y) =>
    MetricCone.HomogeneousEliminationData.symm ((adj_100.filtration_split_iff _).1 hy.the_104)
  rw [hA, hB, hC, cone_sum_compatibility h (par (supported_of_support_subset coordinate_row_pairing)) (par (supported_of_support_subset s0)),
    cone_sum_compatibility h (par (supported_of_support_subset s1)) (par (supported_of_support_subset s0)),
    valuation_condition_of_linear_independent hi, gram_form_smul, valuation_condition_nonzero_smul (neg_ne_zero.2 one_ne_zero)]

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

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
