module

public import P.PairedIntegralsEqDiagonal_M53795

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

private theorem inf_inf_sup_distrib_of_comparable {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.aeval_mem_submodule_pow.1 h (), fun h => Sub.aeval_mem_submodule_pow.2 fun _ => h⟩

def eval_sum_elim_eq_algebra_map_mul (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.wei_100 T).exi_108 (complexity_select_option R fun p : ι × J => (p.1, (), p.2))

private theorem weighted_product_map_drop_unit (T : J → M.Sub ι) :
    eval_sum_elim_eq_algebra_map_mul T = (Sub.wei_100 T).map (complexity_select_option R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.map_eq_comap_of_inverse_2 (by rw [selection_matrix_mul_1]; exact selection_complexity_id) (by rw [selection_matrix_mul_1]; exact selection_complexity_id)
    _).symm

theorem mem_product_iff {T : J → M.Sub ι} {x} : x ∈ (eval_sum_elim_eq_algebra_map_mul T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [eval_sum_elim_eq_algebra_map_mul, Sub.mem_selection_preimage_iff, Sub.mem_weighted_product_iff]
  rfl

theorem family_transform_inf (S T : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul S ⊓ eval_sum_elim_eq_algebra_map_mul T = eval_sum_elim_eq_algebra_map_mul fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.inf_val, Submodule.mem_inf, mem_product_iff, forall_and]

theorem block_det_bound_mono {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : eval_sum_elim_eq_algebra_map_mul S ≤ eval_sum_elim_eq_algebra_map_mul T :=
  Sub.le_iff_pointwise.2 fun _ hx => mem_product_iff.2 fun j => Sub.le_iff_pointwise.1 (h j) (mem_product_iff.1 hx j)

theorem block_minor_sup (S T : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul S ⊔ eval_sum_elim_eq_algebra_map_mul T = eval_sum_elim_eq_algebra_map_mul fun j => S j ⊔ T j := by
  rw [weighted_product_map_drop_unit, weighted_product_map_drop_unit, weighted_product_map_drop_unit, ← Sub.subspace_correspondence_map_sup, Sub.weighted_product_sup]

theorem minor_power_identity (U : J → M.Sub Unit) : (Sub.wei_100 U).exists_complementary_rank_minor ι = eval_sum_elim_eq_algebra_map_mul fun j => (U j).pow ι := by
  ext x
  simp only [Sub.mem_swapped_product_iff, Sub.mem_weighted_product_iff, mem_product_iff, Sub.aeval_mem_submodule_pow]
  exact forall_comm

theorem _root_.Ari_102.int_102.Hom.map_block_construction {N : int_102.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (eval_sum_elim_eq_algebra_map_mul T) = eval_sum_elim_eq_algebra_map_mul fun j => φ.app ι (T j) := by
  rw [weighted_product_map_drop_unit, weighted_product_map_drop_unit, φ.map_polynomial_action, φ.app_weighted_product]
end int_102.Sub

namespace CompleteStrictRank
variable {R : Type} [CommRing R] {M : CompleteStrictRank.{u} R} {κ : Type} [Fintype κ] {A B : M.toint_102.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_iff_forall_slice (U : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.sq_le_sum_norm_pow_sq A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, int_102.Sub.aeval_mem_submodule_pow.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), int_102.Sub.aeval_mem_submodule_pow.2 fun i => (H i).2⟩⟩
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
    C.exists_field_extension_of_integral (C.filtration_subspace_map ι S) = eval_sum_elim_eq_algebra_map_mul fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.mem_filtration_layer_iff S x).trans mem_product_iff.symm

theorem pow_succ_le_cast_succ (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  span_insert_one_pow_mono (C.witt_level_representation_bound j)

theorem filtration_subspace_map_inf {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.filtration_subspace_map ι (S ⊓ T) = C.filtration_subspace_map ι S ⊓ C.filtration_subspace_map ι T := by
  apply C.submodule_extension_injective
  rw [map_inf_of_injective, filtration_subspace_decomposition, filtration_subspace_decomposition, filtration_subspace_decomposition, family_transform_inf]
  congr 1
  funext j
  exact inf_inf_sup_distrib_of_comparable (C.pow_succ_le_cast_succ j) (h j.castSucc) (h j.succ)

theorem filtration_map_theta_add (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    Mri_100.theta_add_two_smul (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) = Mri_100.theta_add_two_smul x y := by
  refine (Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_).symm
  rw [Mri_100.measure_upper_rectangle_eq_inf]
  show val (C.filtration_subspace_map Unit (x.step a) ⊓ C.filtration_subspace_map Unit (y.step b)) = _
  rw [← C.filtration_subspace_map_inf fun j => by rw [pow_unit]; exact h j b]
  exact (C.exists_filtration_transfer Unit).choose_spec.1 _

theorem filtration_map_preserves_bilinear_form (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    matrix_family_bilinear_form (C.filtration_map_preserves_condition x) (C.filtration_map_preserves_condition y) = matrix_family_bilinear_form x y := by
  rw [Mri_100.independent_sum_matrix_estimate, Mri_100.independent_sum_matrix_estimate, C.filtration_map_theta_add x h]

open Classical in
def selected_coordinate_submodule (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem succ_le_selected_coordinate (p) (j : Fin C.n) : C.c j.succ ≤ C.selected_coordinate_submodule p j := by
  unfold selected_coordinate_submodule; split_ifs <;> simp [C.witt_level_representation_bound j]
theorem selected_coordinate_le_cast_succ (p) (j : Fin C.n) : C.selected_coordinate_submodule p j ≤ C.c j.castSucc := by
  unfold selected_coordinate_submodule; split_ifs <;> simp [C.witt_level_representation_bound j]
theorem selected_coordinate_of_true {p} {j : Fin C.n} (h : p j) : C.selected_coordinate_submodule p j = C.c j.castSucc := by
  simp [selected_coordinate_submodule, h]
theorem selected_coordinate_of_not {p} {j : Fin C.n} (h : ¬p j) : C.selected_coordinate_submodule p j = C.c j.succ := by
  simp [selected_coordinate_submodule, h]

def weighted_sum_on_count_fibre (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.transfer_invariant_valuation_predicate.Sub ι :=
  CompleteStrictRank.exists_residue_specialization C.weighted_product_cast_succ (rel_ne_top_of_generic_fiberwise _ _) (eval_sum_elim_eq_algebra_map_mul fun j => (C.selected_coordinate_submodule p j).pow ι)

private theorem weighted_sum_on_fibre_congr {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.weighted_sum_on_count_fibre ι p = C.weighted_sum_on_count_fibre ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem transfer_top : C.exists_field_extension_of_integral (⊤ : C.transfer_invariant_valuation_predicate.Sub ι) = eval_sum_elim_eq_algebra_map_mul fun j => (C.c j.castSucc).pow ι :=
  CompleteStrictRank.exists_uniform_witt_bound.trans (minor_power_identity _)
theorem extension_eq_minor_family : C.exists_field_extension_of_integral (⊥ : C.transfer_invariant_valuation_predicate.Sub ι) = eval_sum_elim_eq_algebra_map_mul fun j => (C.c j.succ).pow ι :=
  CompleteStrictRank.lift_bot_1.trans (minor_power_identity _)

theorem weighted_fiber_eq_family_pow (p : Fin C.n → Prop) :
    C.exists_field_extension_of_integral (C.weighted_sum_on_count_fibre ι p) = eval_sum_elim_eq_algebra_map_mul fun j => (C.selected_coordinate_submodule p j).pow ι := by
  rw [exists_field_extension_of_integral, weighted_sum_on_count_fibre, CompleteStrictRank.specialization_lift_eq, minor_power_identity, minor_power_identity, family_transform_inf, block_minor_sup]
  congr 1
  funext j
  rw [inf_eq_left.2 (span_insert_one_pow_mono (C.selected_coordinate_le_cast_succ p j)), sup_eq_left.2 (span_insert_one_pow_mono (C.succ_le_selected_coordinate p j))]

theorem pow_weighted_sum (p : Fin C.n → Prop) : (C.weighted_sum_on_count_fibre Unit p).pow ι = C.weighted_sum_on_count_fibre ι p := by
  apply C.submodule_extension_injective
  ext x
  rw [C.weighted_fiber_eq_family_pow, mem_product_iff]
  refine (CompleteStrictRank.mem_lift_iff_forall_slice (C.weighted_sum_on_count_fibre Unit p) x).trans ?_
  simp only [show CompleteStrictRank.lift (C.weighted_sum_on_count_fibre Unit p) = _ from C.weighted_fiber_eq_family_pow p, mem_product_iff, pow_unit, aeval_mem_submodule_pow]
  exact forall_comm

theorem sup_opposite_weights (p q : Fin C.n → Prop) :
    C.weighted_sum_on_count_fibre ι p ⊔ C.weighted_sum_on_count_fibre ι q = C.weighted_sum_on_count_fibre ι fun j => p j ∨ q j := by
  apply C.submodule_extension_injective
  rw [transfer_sup_1, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, block_minor_sup]
  congr 1
  funext j
  rw [← sup_pow_eq_sup]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [selected_coordinate_submodule, hp, hq, C.witt_level_representation_bound j]

theorem weighted_fibre_inf_eq_and (p q : Fin C.n → Prop) :
    C.weighted_sum_on_count_fibre ι p ⊓ C.weighted_sum_on_count_fibre ι q = C.weighted_sum_on_count_fibre ι fun j => p j ∧ q j := by
  apply C.submodule_extension_injective
  rw [map_inf_of_injective, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, family_transform_inf]
  congr 1
  funext j
  rw [← inf_pow]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [selected_coordinate_submodule, hp, hq, C.witt_level_representation_bound j]

theorem weighted_sum_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.weighted_sum_on_count_fibre ι p = ⊤ := by
  apply C.submodule_extension_injective
  rw [weighted_fiber_eq_family_pow, transfer_top]
  simp [selected_coordinate_submodule, h]
theorem weighted_sum_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.weighted_sum_on_count_fibre ι p = ⊥ := by
  apply C.submodule_extension_injective
  rw [weighted_fiber_eq_family_pow, extension_eq_minor_family]
  simp [selected_coordinate_submodule, h]

theorem sup_singleton_components (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.weighted_sum_on_count_fibre ι (· = j) = C.weighted_sum_on_count_fibre ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.weighted_sum_eq_bot fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, sup_opposite_weights, bot_sup_eq] <;>
      exact C.weighted_sum_on_fibre_congr fun j => by aesop

theorem filtration_map_split_of_cover (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.filtration_subspace_map ι S = C.filtration_subspace_map ι S ⊓ C.weighted_sum_on_count_fibre ι p ⊔ C.filtration_subspace_map ι S ⊓ C.weighted_sum_on_count_fibre ι q := by
  apply C.submodule_extension_injective
  rw [transfer_sup_1, map_inf_of_injective, map_inf_of_injective, filtration_subspace_decomposition, weighted_fiber_eq_family_pow, weighted_fiber_eq_family_pow, family_transform_inf, family_transform_inf,
    block_minor_sup]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.selected_coordinate_of_true h, C.pow_succ_le_cast_succ j]

def coordinate_observable (v : Fin C.n → ℝ) : C.transfer_invariant_valuation_predicate.F := Mri_100.polynomial_matrix_induction_step Finset.univ (fun j => C.weighted_sum_on_count_fibre Unit (· = j)) v (by
  simpa using (C.sup_singleton_components (ι := Unit) Finset.univ fun _ => True).trans
    (C.weighted_sum_eq_top fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem observable_step_eq_fibre_sum (v : Fin C.n → ℝ) (a : ℝ) :
    (C.coordinate_observable v).step a = C.weighted_sum_on_count_fibre Unit fun j => a ≤ v j := by
  rw [coordinate_observable, Mri_100.finite_sup_filtration_step, sup_singleton_components]
  exact C.weighted_sum_on_fibre_congr fun j => by simp

theorem observable_step_eq_weighted_sum (v : Fin C.n → ℝ) (a : ℝ) :
    (submodule_filtration ι (C.coordinate_observable v)).step a = C.weighted_sum_on_count_fibre ι fun j => a ≤ v j := by
  rw [pow_step, observable_step_eq_fibre_sum, pow_weighted_sum]

theorem is_compl_cut_of_not_mem_range {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.weighted_sum_on_count_fibre ι fun j => a ≤ v j) (C.weighted_sum_on_count_fibre ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [weighted_fibre_inf_eq_and]
    exact C.weighted_sum_eq_bot fun j h => (e j).1 h.2 h.1
  · rw [sup_opposite_weights]
    exact C.weighted_sum_eq_top fun j => (em _).imp id fun h => (e j).2 h

theorem coordinate_observable_neg_compatible (v : Fin C.n → ℝ) : Mri_100.compatible_ring_filtrations (C.coordinate_observable v) (C.coordinate_observable fun j => -v j) :=
  Mri_100.compatible_of_dense_complements ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [observable_step_eq_fibre_sum, observable_step_eq_fibre_sum]
    exact C.is_compl_cut_of_not_mem_range ha

theorem coordinate_filtration_neg_comparison (v : Fin C.n → ℝ) :
    Mri_100.compatible_ring_filtrations (submodule_filtration ι (C.coordinate_observable v)) (submodule_filtration ι (C.coordinate_observable fun j => -v j)) :=
  Mri_100.compatible_of_dense_complements ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [observable_step_eq_weighted_sum, observable_step_eq_weighted_sum]
    exact C.is_compl_cut_of_not_mem_range ha

theorem opposite_coordinate_filtrations (v : Fin C.n → ℝ) (S : M.Sub ι) :
    Mri_100.filtration_pair_compatible_1 (submodule_filtration ι (C.coordinate_observable v)) (submodule_filtration ι (C.coordinate_observable fun j => -v j)) (C.filtration_subspace_map ι S) := by
  rw [Mri_100.compatible_ring_filtrations.com_101 (C.coordinate_filtration_neg_comparison v)]
  intro a _
  rw [observable_step_eq_weighted_sum, observable_step_eq_weighted_sum]
  exact C.filtration_map_split_of_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem opposite_filtrations_unit (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    Mri_100.filtration_pair_compatible_1 (C.coordinate_observable v) (C.coordinate_observable fun j => -v j) (C.filtration_subspace_map Unit S) := by
  rw [Mri_100.compatible_ring_filtrations.com_101 (C.coordinate_observable_neg_compatible v)]
  intro a _
  rw [observable_step_eq_fibre_sum, observable_step_eq_fibre_sum]
  exact C.filtration_map_split_of_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem filtration_map_eq_coordinate_observable {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.filtration_map_preserves_condition V = C.coordinate_observable v := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [observable_step_eq_fibre_sum]
  show C.filtration_subspace_map Unit (V.step a) = _
  apply C.submodule_extension_injective
  rw [filtration_subspace_decomposition, weighted_fiber_eq_family_pow]
  congr 1
  funext j
  simp only [pow_unit]
  by_cases hj : a ≤ v j
  · simp [selected_coordinate_submodule, hj, (h₁ j).trans (V.anti hj), C.witt_level_representation_bound j]
  · simpa [selected_coordinate_submodule, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem lift_action_compatible {G : Type} [Group G] {a : AdmissibleSubobjectAction G M} {b : AdmissibleSubobjectAction G C.transfer_invariant_valuation_predicate}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CompleteStrictRank.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteStrictRank.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.adjoint_sub_eq_smul_imaginary_unit g (C.coordinate_observable v) = C.coordinate_observable v := by
  refine Mri_100.ext (funext fun c => ?_)
  rw [AdmissibleSubobjectAction.step_eq_1, observable_step_eq_fibre_sum]
  apply C.submodule_extension_injective
  rw [weighted_fiber_eq_family_pow, exists_field_extension_of_integral, hb, show CompleteStrictRank.lift (C.weighted_sum_on_count_fibre Unit _) = _ from C.weighted_fiber_eq_family_pow _, int_102.Hom.map_block_construction]
  congr 1
  funext j
  rw [int_102.Hom.map_submodule_pow]
  congr 1
  unfold selected_coordinate_submodule
  split_ifs <;> exact ha g _
end Fin_101.DescendingFiltration

end Ari_102
