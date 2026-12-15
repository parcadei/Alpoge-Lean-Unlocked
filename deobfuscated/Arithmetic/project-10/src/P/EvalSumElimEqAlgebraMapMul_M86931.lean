module

public import P.PairedIntegralsEqDiagonal_M53795

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => aeval_mem_submodule_pow.trans ⟨fun h => h (), fun h _ => h⟩

def eval_sum_elim_eq_algebra_map_mul (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.wei_100 T).exi_108 (complexity_select_option R fun p : ι × J => (p.1, (), p.2))

theorem mem_product_iff {T : J → M.Sub ι} {x} : x ∈ (eval_sum_elim_eq_algebra_map_mul T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  mem_selection_preimage_iff.trans mem_weighted_product_iff

theorem family_transform_inf (S T : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul S ⊓ eval_sum_elim_eq_algebra_map_mul T = eval_sum_elim_eq_algebra_map_mul fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [inf_val, Submodule.mem_inf, mem_product_iff, forall_and]

theorem block_det_bound_mono {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : eval_sum_elim_eq_algebra_map_mul S ≤ eval_sum_elim_eq_algebra_map_mul T := monotone_setoid_comap _ (weighted_product_mono h)

theorem block_minor_sup (S T : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul S ⊔ eval_sum_elim_eq_algebra_map_mul T = eval_sum_elim_eq_algebra_map_mul fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (block_det_bound_mono fun _ => le_sup_left) (block_det_bound_mono fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_product_iff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, mem_product_iff.2 ha, fun p => b p.2.2 p.1, mem_product_iff.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem minor_power_identity (U : J → M.Sub Unit) : (Sub.wei_100 U).exists_complementary_rank_minor ι = eval_sum_elim_eq_algebra_map_mul fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [mem_swapped_product_iff, mem_weighted_product_iff, mem_product_iff, aeval_mem_submodule_pow]
    exact forall_comm

theorem _root_.Ari_102.int_102.Hom.map_block_construction {N : int_102.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (eval_sum_elim_eq_algebra_map_mul T) = eval_sum_elim_eq_algebra_map_mul fun j => φ.app ι (T j) := by
  rw [eval_sum_elim_eq_algebra_map_mul, φ.matrix_identity_2, φ.app_weighted_product, eval_sum_elim_eq_algebra_map_mul]
end int_102.Sub

namespace CompleteStrictRank
variable {R : Type} [CommRing R] {M : CompleteStrictRank.{u} R} {κ : Type} [Fintype κ] {A B : M.toint_102.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_iff_forall_slice (U : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, int_102.Sub.aeval_mem_submodule_pow.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), int_102.Sub.aeval_mem_submodule_pow.2 fun i => (hx i).2⟩⟩
end CompleteStrictRank

namespace Fin_101.DescendingFiltration
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} (C : M.DescendingFiltration) {ι : Type} [Fintype ι]
open int_102.Sub MetricCone

def exists_field_extension_of_integral (S : C.transfer_invariant_valuation_predicate.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteStrictRank.lift S
theorem valuation_algebra_map_le_one_of_mem {S T : C.transfer_invariant_valuation_predicate.Sub ι} : C.exists_field_extension_of_integral S ≤ C.exists_field_extension_of_integral T ↔ S ≤ T := CompleteStrictRank.power_growth_estimate
theorem submodule_extension_injective : Function.Injective (C.exists_field_extension_of_integral (ι := ι)) := CompleteStrictRank.linear_disjointness_of_preserves_independence
theorem map_inf_of_injective (S T : C.transfer_invariant_valuation_predicate.Sub ι) : C.exists_field_extension_of_integral (S ⊓ T) = C.exists_field_extension_of_integral S ⊓ C.exists_field_extension_of_integral T := CompleteStrictRank.sum_infinite_places_comap S T
theorem transfer_sup_1 (S T : C.transfer_invariant_valuation_predicate.Sub ι) : C.exists_field_extension_of_integral (S ⊔ T) = C.exists_field_extension_of_integral S ⊔ C.exists_field_extension_of_integral T := CompleteStrictRank.lift_sup_1 S T

theorem filtration_subspace_decomposition (S : M.Sub ι) :
    C.exists_field_extension_of_integral (C.filtration_subspace_map ι S) = eval_sum_elim_eq_algebra_map_mul fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  int_102.Sub.ext fun x => (C.mem_filtration_layer_iff S x).trans mem_product_iff.symm

theorem pow_succ_le_cast_succ (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := span_insert_one_pow_mono (C.witt_level_representation_bound j)

theorem filtration_subspace_map_inf {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.filtration_subspace_map ι (S ⊓ T) = C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T := by
  refine C.submodule_extension_injective ?_
  rw [map_inf_of_injective, filtration_subspace_decomposition, filtration_subspace_decomposition, filtration_subspace_decomposition, family_transform_inf]
  refine congrArg eval_sum_elim_eq_algebra_map_mul (funext fun j => ?_)
  have l := C.pow_succ_le_cast_succ (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem filtration_map_theta_add (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    Mri_100.theta_add_two_smul (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) = Mri_100.theta_add_two_smul x y :=
  Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [Mri_100.measure_upper_rectangle_eq_inf]
    exact (C.siegel_value_le_of_polynomial_map.rank_transport_eq Unit _).symm.trans
      (congrArg eta_100 (C.filtration_subspace_map_inf fun j => by rw [pow_unit]; exact h j b))

theorem filtration_map_preserves_bilinear_form (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    matrix_family_bilinear_form (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) = matrix_family_bilinear_form x y := by rw [Mri_100.independent_sum_matrix_estimate, Mri_100.independent_sum_matrix_estimate, C.filtration_map_theta_add x h]

open Classical in
def selected_coordinate_submodule (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem succ_le_selected_coordinate (p) (j : Fin C.n) : C.c j.succ ≤ C.selected_coordinate_submodule p j := by
  rw [selected_coordinate_submodule]; split_ifs; exacts [C.witt_level_representation_bound j, le_rfl]
theorem selected_coordinate_le_cast_succ (p) (j : Fin C.n) : C.selected_coordinate_submodule p j ≤ C.c j.castSucc := by
  rw [selected_coordinate_submodule]; split_ifs; exacts [le_rfl, C.witt_level_representation_bound j]
theorem selected_coordinate_of_true {p} {j : Fin C.n} (h : p j) : C.selected_coordinate_submodule p j = C.c j.castSucc := ite_eq_left h
theorem selected_coordinate_of_not {p} {j : Fin C.n} (h : ¬p j) : C.selected_coordinate_submodule p j = C.c j.succ := ite_eq_right h

def weighted_sum_on_count_fibre (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.transfer_invariant_valuation_predicate.Sub ι :=
  CompleteStrictRank.exists_residue_specialization C.weighted_product_cast_succ (rel_ne_top_of_generic_fiberwise _ _) (eval_sum_elim_eq_algebra_map_mul fun j => (C.selected_coordinate_submodule p j).pow ι)

theorem transfer_top : C.exists_field_extension_of_integral (⊤ : C.transfer_invariant_valuation_predicate.Sub ι) = eval_sum_elim_eq_algebra_map_mul fun j => (C.c j.castSucc).pow ι :=
  CompleteStrictRank.exists_uniform_witt_bound.trans (minor_power_identity _)
theorem extension_eq_minor_family : C.exists_field_extension_of_integral (⊥ : C.transfer_invariant_valuation_predicate.Sub ι) = eval_sum_elim_eq_algebra_map_mul fun j => (C.c j.succ).pow ι :=
  CompleteStrictRank.lift_bot_1.trans (minor_power_identity _)

theorem weighted_fiber_eq_family_pow (p : Fin C.n → Prop) : C.exists_field_extension_of_integral (C.weighted_sum_on_count_fibre ι p) = eval_sum_elim_eq_algebra_map_mul fun j => (C.selected_coordinate_submodule p j).pow ι := by
  refine (CompleteStrictRank.specialization_lift_eq _).trans ?_
  rw [minor_power_identity, minor_power_identity, inf_eq_left.2 (block_det_bound_mono fun j => span_insert_one_pow_mono (C.selected_coordinate_le_cast_succ p j)),
    sup_eq_left.2 (block_det_bound_mono fun j => span_insert_one_pow_mono (C.succ_le_selected_coordinate p j))]

theorem pow_weighted_sum (p : Fin C.n → Prop) : (C.weighted_sum_on_count_fibre Unit p).pow ι = C.weighted_sum_on_count_fibre ι p := by
  refine C.submodule_extension_injective (int_102.Sub.ext fun x => (CompleteStrictRank.mem_lift_iff_forall_slice _ x).trans ?_)
  change (∀ i, _ ∈ (C.exists_field_extension_of_integral (C.weighted_sum_on_count_fibre Unit p)).1) ↔ _
  simp only [weighted_fiber_eq_family_pow, mem_product_iff, aeval_mem_submodule_pow, forall_const]
  exact forall_comm

theorem sup_opposite_weights (p q : Fin C.n → Prop) : C.weighted_sum_on_count_fibre ι p ⊔ C.weighted_sum_on_count_fibre ι q = C.weighted_sum_on_count_fibre ι fun j => p j ∨ q j := by
  refine C.submodule_extension_injective ?_
  rw [transfer_sup_1, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, block_minor_sup]
  refine congrArg eval_sum_elim_eq_algebra_map_mul (funext fun j => ?_)
  rw [← sup_pow_eq_sup]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [selected_coordinate_submodule, hp, hq, C.witt_level_representation_bound j]

theorem weighted_fibre_inf_eq_and (p q : Fin C.n → Prop) : C.weighted_sum_on_count_fibre ι p ⊓ C.weighted_sum_on_count_fibre ι q = C.weighted_sum_on_count_fibre ι fun j => p j ∧ q j := by
  refine C.submodule_extension_injective ?_
  rw [map_inf_of_injective, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, family_transform_inf]
  refine congrArg eval_sum_elim_eq_algebra_map_mul (funext fun j => ?_)
  rw [← inf_pow]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [selected_coordinate_submodule, hp, hq, C.witt_level_representation_bound j]

theorem weighted_sum_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.weighted_sum_on_count_fibre ι p = ⊤ :=
  C.submodule_extension_injective (by simp only [weighted_fiber_eq_family_pow, transfer_top, C.selected_coordinate_of_true (h _)])
theorem weighted_sum_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.weighted_sum_on_count_fibre ι p = ⊥ :=
  C.submodule_extension_injective (by simp only [weighted_fiber_eq_family_pow, extension_eq_minor_family, C.selected_coordinate_of_not (h _)])

theorem sup_singleton_components (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.weighted_sum_on_count_fibre ι (· = j) = C.weighted_sum_on_count_fibre ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.weighted_sum_eq_bot]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, sup_opposite_weights]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem filtration_map_split_of_cover (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.filtration_subspace_map ι S = C.filtration_subspace_map ι S ⊓ C.weighted_sum_on_count_fibre ι p ⊔ C.filtration_subspace_map ι S ⊓ C.weighted_sum_on_count_fibre ι q := by
  refine le_antisymm (C.valuation_algebra_map_le_one_of_mem.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [transfer_sup_1, map_inf_of_injective, map_inf_of_injective, filtration_subspace_decomposition, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, family_transform_inf, family_transform_inf, block_minor_sup]
  refine block_det_bound_mono fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.pow_succ_le_cast_succ j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.selected_coordinate_of_true e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.selected_coordinate_of_true e]))

def coordinate_observable (v : Fin C.n → ℝ) : C.transfer_invariant_valuation_predicate.F := Mri_100.polynomial_matrix_induction_step Finset.univ (fun j => C.weighted_sum_on_count_fibre Unit (· = j)) v (by
  simpa [C.weighted_sum_eq_top] using C.sup_singleton_components (ι := Unit) Finset.univ fun _ => True)

theorem observable_step_eq_fibre_sum (v : Fin C.n → ℝ) (a : ℝ) : (C.coordinate_observable v).step a = C.weighted_sum_on_count_fibre Unit fun j => a ≤ v j := by
  rw [coordinate_observable, Mri_100.finite_sup_filtration_step, sup_singleton_components]; simp

theorem observable_step_eq_weighted_sum (v : Fin C.n → ℝ) (a : ℝ) : (submodule_filtration ι (C.coordinate_observable v)).step a = C.weighted_sum_on_count_fibre ι fun j => a ≤ v j := by
  rw [pow_step, observable_step_eq_fibre_sum, pow_weighted_sum]

theorem is_compl_cut_of_not_mem_range {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.weighted_sum_on_count_fibre ι fun j => a ≤ v j) (C.weighted_sum_on_count_fibre ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, weighted_fibre_inf_eq_and]
    exact C.weighted_sum_eq_bot fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, sup_opposite_weights]
    exact C.weighted_sum_eq_top fun j => (le_total a (v j)).imp_right neg_le_neg

theorem coordinate_observable_neg_compatible (v : Fin C.n → ℝ) : Mri_100.compatible_ring_filtrations (C.coordinate_observable v) (C.coordinate_observable fun j => -v j) :=
  Mri_100.compatible_of_dense_complements ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [observable_step_eq_fibre_sum, observable_step_eq_fibre_sum]; exact C.is_compl_cut_of_not_mem_range ha

theorem coordinate_filtration_neg_comparison (v : Fin C.n → ℝ) : Mri_100.compatible_ring_filtrations (submodule_filtration ι (C.coordinate_observable v)) (submodule_filtration ι (C.coordinate_observable fun j => -v j)) :=
  Mri_100.compatible_of_dense_complements ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [observable_step_eq_weighted_sum, observable_step_eq_weighted_sum]; exact C.is_compl_cut_of_not_mem_range ha

theorem opposite_coordinate_filtrations (v : Fin C.n → ℝ) (S : M.Sub ι) :
    Mri_100.filtration_pair_compatible_1 (submodule_filtration ι (C.coordinate_observable v)) (submodule_filtration ι (C.coordinate_observable fun j => -v j)) (C.filtration_subspace_map ι S) :=
  ((C.coordinate_filtration_neg_comparison v).com_101 _).2 fun a _ => by
    rw [observable_step_eq_weighted_sum, observable_step_eq_weighted_sum]
    exact C.filtration_map_split_of_cover S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem opposite_filtrations_unit (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    Mri_100.filtration_pair_compatible_1 (C.coordinate_observable v) (C.coordinate_observable fun j => -v j) (C.filtration_subspace_map Unit S) :=
  ((C.coordinate_observable_neg_compatible v).com_101 _).2 fun a _ => by
    rw [observable_step_eq_fibre_sum, observable_step_eq_fibre_sum]
    exact C.filtration_map_split_of_cover S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem filtration_map_eq_coordinate_observable {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.filtration_map_preserves_condition V = C.coordinate_observable v := by
  refine Mri_100.ext (funext fun a => C.submodule_extension_injective ?_)
  rw [observable_step_eq_fibre_sum, weighted_fiber_eq_family_pow]
  refine (C.filtration_subspace_decomposition _).trans (congrArg eval_sum_elim_eq_algebra_map_mul (funext fun j => ?_))
  simp only [pow_unit]
  rcases le_or_gt a (v j) with e | e
  · rw [C.selected_coordinate_of_true e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.witt_level_representation_bound j)]
  · rw [C.selected_coordinate_of_not e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem lift_action_compatible {G : Type} [Group G] {a : AdmissibleSubobjectAction G M} {b : AdmissibleSubobjectAction G C.transfer_invariant_valuation_predicate}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CompleteStrictRank.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteStrictRank.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.adjoint_sub_eq_smul_imaginary_unit g (C.coordinate_observable v) = C.coordinate_observable v := by
  refine Mri_100.ext (funext fun t => C.submodule_extension_injective ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.exists_field_extension_of_integral _) = C.exists_field_extension_of_integral _
  rw [observable_step_eq_fibre_sum, weighted_fiber_eq_family_pow, int_102.Hom.map_block_construction]
  refine congrArg eval_sum_elim_eq_algebra_map_mul (funext fun j => ?_)
  rw [int_102.Hom.map_submodule_pow, selected_coordinate_submodule, apply_ite ((a.hom g).app Unit), ha, ha]
end Fin_101.DescendingFiltration

end Ari_102
