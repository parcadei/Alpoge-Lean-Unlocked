module
public import P.NumberFieldScalarExtension_M03944
public import P.DomainMul_M02695

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace MatrixReindexing_2

theorem map_sum_submodule_block_diagonal {R : Type} [CommRing R] {M : int_102 R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.sum_index_submodule B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).sum_index_submodule (B.map u) := by
  ext y
  simp only [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_sum_index_submodule_iff]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [matrix_action_from_blocks]
      simp only [Sum.elim_inl, zero_matrix_action, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [matrix_action_from_blocks]
      simp only [Sum.elim_inr, zero_matrix_action, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, h_mem_2362⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [matrix_action_from_blocks]
      simp only [Sum.elim_inl, zero_matrix_action, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [matrix_action_from_blocks]
      simp only [Sum.elim_inr, zero_matrix_action, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun h_mem_2362 k

theorem cast_int_selection_matrix (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : cast_int_matrix K (complexity_select_option ℤ f) = complexity_select_option K f := by
  ext k i
  simp only [cast_int_matrix, complexity_select_option, Matrix.map_apply]
  split_ifs <;> simp

theorem base_change_complexity_select {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : derivation_frame_base_change b (complexity_select_option L f) = complexity_select_option ℚ (Prod.map f id) := by
  ext p q
  simp only [derivation_frame_base_change, complexity_select_option]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem reduction_map_reindex (A : DenseRationalPlaceSystem) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (complexity_select_option ℚ f)) = (A.red P Z).map (complexity_select_option _ f) := by
  have h1 := (A.relation_bound_map_int_matrix P (complexity_select_option ℤ f) Z).1
  have h2 := (A.relation_bound_map_int_matrix P (complexity_select_option ℤ f.symm) (Z.map (complexity_select_option ℚ f))).1
  simp only [cast_int_selection_matrix] at h1 h2
  rw [int_102.Sub.ring_map_comp_compatible, selection_matrix_mul_1, Equiv.self_comp_symm, selection_complexity_id, int_102.Sub.map_one_1] at h2
  refine le_antisymm ?_ h1
  have h3 := int_102.Sub.map_monomial_1 (complexity_select_option _ f) h2
  rwa [int_102.Sub.ring_map_comp_compatible, selection_matrix_mul_1, Equiv.symm_comp_self, selection_complexity_id, int_102.Sub.map_one_1] at h3

end MatrixReindexing_2

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P)

theorem chart_sum_submodule {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : chart_linear_comp_eq_transition.W.M.Sub κ) (S' : chart_linear_comp_eq_transition.W.M.Sub κ') :
    chart_linear_comp_eq_transition.e (κ ⊕ κ') (S.sum_index_submodule S') =
      ((chart_linear_comp_eq_transition.e κ S).sum_index_submodule (chart_linear_comp_eq_transition.e κ' S')).map (complexity_select_option ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (s := complexity_select_option ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [selection_matrix_mul_1, Equiv.symm_comp_self, selection_complexity_id])
    (by rw [selection_matrix_mul_1, Equiv.self_comp_symm, selection_complexity_id])]
  rw [int_102.Sub.sum_index_submodule_eq_inf, map_inf, chart_linear_comp_eq_transition.matrix_subspace_compatibility, chart_linear_comp_eq_transition.matrix_subspace_compatibility, MatrixReindexing_2.base_change_complexity_select, MatrixReindexing_2.base_change_complexity_select]
  ext x
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff]
  exact Iff.rfl

theorem basis_image_matrix_sum {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    basis_image_matrix ω ι (κ ⊕ κ') * complexity_select_option (prime_field_alg_closure P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (basis_image_matrix ω ι κ) 0 0 (basis_image_matrix ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [complexity_select_option, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [basis_image_matrix, Matrix.fromBlocks]
  · intro p _ hp
    simp only [complexity_select_option]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem integral_basis_reduction_sum (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : chart_linear_comp_eq_transition.W.M.Sub κ) (S' : chart_linear_comp_eq_transition.W.M.Sub κ') :
    chart_linear_comp_eq_transition.integral_basis_reduction ω ι (S.sum_index_submodule S') = (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S).sum_index_submodule (chart_linear_comp_eq_transition.integral_basis_reduction ω ι S') := by
  simp only [NumberFieldScalarExtension.integral_basis_reduction]
  rw [chart_linear_comp_eq_transition.chart_sum_submodule S S', MatrixReindexing_2.reduction_map_reindex, A.scalar_extension_subspace_comparison, int_102.Sub.ring_map_comp_compatible, basis_image_matrix_sum ω ι,
    MatrixReindexing_2.map_sum_submodule_block_diagonal]

end NumberFieldScalarExtension

end com_125.Field
