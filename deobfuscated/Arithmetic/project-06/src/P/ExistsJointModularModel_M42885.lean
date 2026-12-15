import P.ExistsJointModularModel_M63186

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 int_102

section Closed
variable (T : Closed_1) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem Closed_1.mem_complexity_select {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.exi_108 (complexity_select_option ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.map_eq_comap_of_inverse_2 (inverse_selection_mul_selection e) (by simpa using inverse_selection_mul_selection e.symm)]
  exact T.matrix_mem_1 _ X hX

def model_sublattice (ι : Type) [Fintype ι] : Sublattice ((T.toint_102.exists_joint_modular_model n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def translate_subspace (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toint_102.exists_joint_modular_model n).Sub ι) : (T.toint_102.exists_joint_modular_model n).Sub ι :=
  flat.symm (T.exists_uniform_valuation_bound_of_is_algebraic t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem mem_model_sublattice_iff {A : (T.toint_102.exists_joint_modular_model n).Sub ι} : A ∈ model_sublattice T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flat_translate (t : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) : flat (translate_subspace T n t A) = T.exists_uniform_valuation_bound_of_is_algebraic t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_translate_lift_pow (t : ℝ) (ι : Type) [Fintype ι] :
    flat (translate_subspace T n t ((lift_subobject n T.o).pow ι)) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow (ι × n)) := by
  rw [flat_translate, flat_lift_pow]

omit [DecidableEq n] [Nonempty n] in
theorem coordinate_sublattice_le_model (ι : Type) [Fintype ι] : coordinate_sublattice T.toCommensurableSublatticeFamily n ι ≤ model_sublattice T n ι :=
  fun _ hA => T.matrix_card_le _ hA

omit [DecidableEq n] [Nonempty n] in
theorem bot_mem_model (ι : Type) [Fintype ι] : ⊥ ∈ model_sublattice T n ι := by
  rw [mem_model_sublattice_iff, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem map_mem_model (t : Matrix κ ι ℤ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    A.map t ∈ model_sublattice T n κ := by
  rw [mem_model_sublattice_iff, derivation_compatibility_of_basis]
  exact T.matrix_mem_1 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_comap_mem_model (t : Matrix κ ι ℤ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι)
    (B : (T.toint_102.exists_joint_modular_model n).Sub κ) (hB : B ∈ model_sublattice T n κ) : A ⊓ B.exi_108 t ∈ model_sublattice T n ι := by
  rw [mem_model_sublattice_iff, OrderIso.map_inf, flat_map_tensor_identity]
  exact T.subspace_correspondence_inf_matrix _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem direct_sum_mem_model (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) (B : (T.toint_102.exists_joint_modular_model n).Sub κ)
    (hB : B ∈ model_sublattice T n κ) : A.sum_index_submodule B ∈ model_sublattice T n (ι ⊕ κ) := by
  rw [mem_model_sublattice_iff, flat_submodule_sum_prod_reindex]
  exact Closed_1.mem_complexity_select T _ (T.matrix_mem_closed _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem translate_mem_model (t : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    translate_subspace T n t A ∈ model_sublattice T n ι := by
  rw [mem_model_sublattice_iff, flat_translate]
  exact T.iterate_mem_ratio_closure t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem translate_eq_scale_order_iso (t : ℝ) (A : coordinate_sublattice T.toCommensurableSublatticeFamily n ι) :
    translate_subspace T n t A.1 = (scale_order_iso T.toCommensurableSublatticeFamily n (-t) ι A).1 := flat.injective <| by
  rw [flat_translate, flat_shift]
  exact T.matrix_family_identity t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem translate_le_self (t : ℝ) (ht : 0 ≤ t) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    translate_subspace T n t A ≤ A := by
  rw [← flat.le_iff_le, flat_translate]
  exact T.ackermann_iterate_bound t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem translate_sup_shift_eq (t φ : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    translate_subspace T n t A ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι) =
      translate_subspace T n t (A ⊔ translate_subspace T n (φ - t) ((lift_subobject n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flat_translate, flat_translate_lift_pow, flat_translate, OrderIso.map_sup, flat_translate_lift_pow]
  exact T.shift_sup_initial t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sup_translate_mem_coordinate_sublattice (φ : ℝ) (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) :
    A ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι) ∈ coordinate_sublattice T.toCommensurableSublatticeFamily n ι := by
  rw [mem_coordinate_sublattice_iff_2, OrderIso.map_sup, flat_translate_lift_pow]
  exact T.matrix_mem φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem distance_eq_sup_truncations (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ model_sublattice T n ι) (B : (T.toint_102.exists_joint_modular_model n).Sub ι)
    (hB : B ∈ model_sublattice T n ι) : subspace_distance T.toCompleteStrictRank n A B = ⨆ φ : ℕ, subspace_distance T.toCompleteStrictRank n
      (A ⊔ B ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι)) (B ⊔ translate_subspace T n φ ((lift_subobject n T.o).pow ι)) := by
  simp only [subspace_distance, OrderIso.map_sup, flat_translate_lift_pow]
  rw [← ENNReal.iSup_div, T.relative_measure_eq_of_le _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem exists_model_of_compatible_truncations (A : ℕ → (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : ∀ k, A k ∈ coordinate_sublattice T.toCommensurableSublatticeFamily n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ translate_subspace T n k ((lift_subobject n T.o).pow ι)) :
    ∃ B ∈ model_sublattice T n ι, ∀ k : ℕ, B ⊔ translate_subspace T n k ((lift_subobject n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_translate_lift_pow]
  refine ⟨flat.symm B, by rw [mem_model_sublattice_iff, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flat_translate_lift_pow]
  exact hk k

omit [DecidableEq n] in
theorem truncated_distance_bound (A : (T.toint_102.exists_joint_modular_model n).Sub ι) (hA : A ∈ coordinate_sublattice T.toCommensurableSublatticeFamily n ι) :
    Tendsto (fun φ : ℝ => subspace_distance T.toCompleteStrictRank n A (translate_subspace T n (-φ) ((lift_subobject n T.o).pow ι)) +
      subspace_distance T.toCompleteStrictRank n (translate_subspace T n φ ((lift_subobject n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [subspace_distance, flat_translate_lift_pow, ← ENNReal.add_div]
  exact (tendsto_div_card_zero_iff (n := n)).2 (T.tails _ hA)

def Closed_1.exists_joint_modular_model : Closed_1 where
  toCommensurableSublatticeFamily := CommensurableSublatticeFamily.exists_joint_modular_model T.toCommensurableSublatticeFamily n
  C := model_sublattice T n
  matrix_card_le := coordinate_sublattice_le_model T n
  bot_mem' := bot_mem_model T n
  matrix_mem_1 := fun {_ _} [_] [_] t A hA => map_mem_model T n t A hA
  subspace_correspondence_inf_matrix := fun {_ _} [_] [_] t A hA B hB => inf_comap_mem_model T n t A hA B hB
  matrix_mem_closed := fun {_ _} [_] [_] A hA B hB => direct_sum_mem_model T n A hA B hB
  exists_uniform_valuation_bound_of_is_algebraic := translate_subspace T n
  iterate_mem_ratio_closure := fun t {_} [_] A hA => translate_mem_model T n t A hA
  matrix_family_identity := fun t {_} [_] A => translate_eq_scale_order_iso T n t A
  ackermann_iterate_bound := fun t ht {_} [_] A hA => translate_le_self T n t ht A hA
  shift_sup_initial := fun t φ {_} [_] A hA => translate_sup_shift_eq T n t φ A hA
  matrix_mem := fun φ {_} [_] A hA => sup_translate_mem_coordinate_sublattice T n φ A hA
  relative_measure_eq_of_le := fun {_} [_] A hA B hB => distance_eq_sup_truncations T n A hA B hB
  limit := fun {_} [_] A hA h => exists_model_of_compatible_truncations T n A hA h
  tails := fun {_} [_] A hA => truncated_distance_bound T n A hA

def Closed_1.model_subobject_reindexing : SubobjectReindexing T (Closed_1.exists_joint_modular_model T n) n where
  e _ _ := flat
  map t S := by rw [matrix_tensor_identity_eq_tensor_identity]; exact derivation_compatibility_of_basis t S
  comap t S := by rw [matrix_tensor_identity_eq_tensor_identity]; exact flat_map_tensor_identity t S
  rel S S' := card_mul_div_card _
  o ι _ := flat_lift_pow ι
  mem _ := Iff.rfl
  exists_uniform_valuation_bound_of_is_algebraic t _ _ S := flat_translate T n t S
end Closed

theorem finite_matrix_theorem : exists_subobject_reindexing_1 := fun T n _ _ _ => ⟨Closed_1.exists_joint_modular_model T n, ⟨Closed_1.model_subobject_reindexing T n⟩⟩

end w_arith.AllDegreesForm_1
