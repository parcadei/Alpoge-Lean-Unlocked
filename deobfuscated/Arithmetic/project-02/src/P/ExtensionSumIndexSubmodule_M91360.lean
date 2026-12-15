import P.DistLeOfRareResidueError_M67198

open Ari_102
open scoped ENNReal

namespace w_arith.AllDegreesForm_1

private theorem select_option_prod_map {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrix_tensor_identity n (complexity_select_option ℤ f) = complexity_select_option ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [matrix_tensor_identity, complexity_select_option, Prod.ext_iff, hj, hi, eq_comm]

private theorem inf_projection_preimages {M : int_102 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.exi_108 (matrix_tensor_identity n (complexity_select_option ℤ Sum.inl)) ⊓ Y.exi_108 (matrix_tensor_identity n (complexity_select_option ℤ Sum.inr)) =
      (X.sum_index_submodule Y).map (complexity_select_option ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [select_option_prod_map, select_option_prod_map]
  ext y
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_map_reindex_iff, int_102.Sub.mem_sum_index_submodule_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed_1} {n : Type} [Fintype n] [DecidableEq n] (h : SubobjectReindexing T T' n) (a : T.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index))

private def prime_subspace_transform (g : configuration_permutation_subgroup prime_measure_index) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem equiv_action_apply (g : configuration_permutation_subgroup prime_measure_index) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (prime_subspace_transform h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem extension_sum_index_submodule {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.sum_index_submodule B) = ((h.e ι S).sum_index_submodule (h.e κ B)).map (complexity_select_option ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [int_102.Sub.sum_index_submodule_eq_inf, OrderIso.map_inf, h.comap, h.comap, inf_projection_preimages]

end Power

theorem finite_submodule_theorem : prime_local_field_condition := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := prime_subspace_transform h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, subspace_correspondence_inf_matrix := ?_,
    sum_index_submodule := ?_, exists_uniform_valuation_bound_of_is_algebraic := ?_ }, fun g ι _ S => equiv_action_apply h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [equiv_action_apply]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [equiv_action_apply, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_action_apply]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (prime_subspace_transform h a g S) (prime_subspace_transform h a g S')
    rw [equiv_action_apply, equiv_action_apply, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [equiv_action_apply, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [equiv_action_apply, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [equiv_action_apply, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [equiv_action_apply, OrderIso.map_inf, h.comap]
    exact a.subspace_correspondence_inf_matrix g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [equiv_action_apply, extension_sum_index_submodule]
    rw [a.map g _ _ (T.matrix_mem_closed _ (hC hS) _ (hC hB)), a.sum_index_submodule g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_action_apply, h.exists_uniform_valuation_bound_of_is_algebraic]
    exact a.exists_uniform_valuation_bound_of_is_algebraic g t _ (hC hS)

end w_arith.AllDegreesForm_1
