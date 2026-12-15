module
public import P.PadicComplexValuation_M73159
public import P.DomainMul_M02695
public import P.RelNeTopOfGenericFiberwise_M88228
public import P.ImageTopEqPower_M50779
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.LatticeProductComparison_M66684

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace MatrixReindexing


theorem equiv_matrix_mul_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    reindexing_matrix ℚ f * reindexing_matrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexing_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section EquivariantDomainMap
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem inl_matrix_reindex : derivation_frame_base_change b (complexity_select_option L (Sum.inl : κ → κ ⊕ κ')) =
    complexity_select_option ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply]
    · simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix]
  · intro x _ hx
    simp [complexity_select_option, hx]
  · simp

theorem inr_matrix_reindex : derivation_frame_base_change b (complexity_select_option L (Sum.inr : κ' → κ ⊕ κ')) =
    complexity_select_option ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [derivation_frame_base_change, complexity_select_option, reindexing_matrix, Finsupp.single_apply]
  · intro x _ hx
    simp [complexity_select_option, hx]
  · simp

end EquivariantDomainMap

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem extension_sum_index_submodule (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_index_submodule S') =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib κ κ' h.D).symm (DenseRationalPlaceSystem.is_big_o_finset_sum (h.e κ S) (h.e κ' S')) := by
  dsimp only [DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes, DenseRationalPlaceSystem.is_big_o_finset_sum]
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (s := reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    int_102.Sub.sum_index_submodule_eq_inf, int_102.Sub.sum_index_submodule_eq_inf, map_inf, h.matrix_subspace_compatibility, h.matrix_subspace_compatibility, int_102.Sub.comap_inf_1, int_102.Sub.matrix_pullback_comp,
    int_102.Sub.matrix_pullback_comp, inl_matrix_reindex, inr_matrix_reindex]


theorem residue_basis_lifts_base_change {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    derivation_frame_base_change ω (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) =
      (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [derivation_frame_base_change, PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [derivation_frame_base_change, PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [derivation_frame_base_change, PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [derivation_frame_base_change, PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [derivation_frame_base_change, PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply, Finsupp.single_apply]

theorem sum_prod_coordinate_compatibility (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).sum_index_submodule S') =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib κ κ' h.D).symm (DenseRationalPlaceSystem.is_big_o_finset_sum ⊤ (h.e κ' S')) := by
  rw [extension_sum_index_submodule, map_top]

end MatrixReindexing

end com_125.Field
