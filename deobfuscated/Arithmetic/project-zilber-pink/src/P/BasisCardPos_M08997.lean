module
public import P.IndependentDescentMono_M39298
public import P.DomainMul_M02695
public import P.DegreeBoundOfCoordinatesMem_M44989

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace com_125.Field
open Ari_102

namespace GaloisBasis

section h_arg_6051
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem base_change_complexity_select {κ ι : Type} (f : κ → ι) : derivation_frame_base_change b (complexity_select_option L f) = complexity_select_option ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [derivation_frame_base_change, complexity_select_option, hi, hc, Finsupp.single_apply]

theorem reindexing_matrix_eq_inverse (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : reindexing_matrix R e = complexity_select_option R e.symm := by
  ext k i
  unfold reindexing_matrix complexity_select_option
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end h_arg_6051

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem basis_card_pos : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem extension_sum_index_submodule (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_index_submodule S') =
      DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (Equiv.sumProdDistrib κ κ' h.D).symm (DenseRationalPlaceSystem.is_big_o_finset_sum (h.e κ S) (h.e κ' S')) := by
  have polynomial_criterion_of_level_bounds : complexity_select_option ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * complexity_select_option ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [selection_matrix_mul_1, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, selection_complexity_id]
  have hst : complexity_select_option ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * complexity_select_option ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [selection_matrix_mul_1, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, selection_complexity_id]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = int_102.Sub.map (reindexing_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (int_102.Sub.sum_index_submodule (h.e κ S) (h.e κ' S'))
  rw [int_102.Sub.sum_index_submodule_eq_inf S S', map_inf, h.matrix_subspace_compatibility, h.matrix_subspace_compatibility, base_change_complexity_select, base_change_complexity_select, int_102.Sub.sum_index_submodule_eq_inf (h.e κ S),
    reindexing_matrix_eq_inverse, Equiv.symm_symm, int_102.Sub.map_eq_comap_of_inverse_2 polynomial_criterion_of_level_bounds hst, int_102.Sub.comap_inf_1, int_102.Sub.matrix_pullback_comp,
    int_102.Sub.matrix_pullback_comp, selection_matrix_mul_1, selection_matrix_mul_1, h1, h2]

end GaloisBasis

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem sublattice_weight_nonpos (S : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) : h.finite_model_statistic S ≤ 0 := by
  unfold finite_model_statistic
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.generated_sublattice_restrict_scalars S hS)) (Nat.cast_nonneg _)

theorem finite_model_statistic_sum (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') :
    h.finite_model_statistic (S.sum_index_submodule S') = h.finite_model_statistic S + h.finite_model_statistic S' := by
  unfold finite_model_statistic
  have hW := h.generated_sublattice_restrict_scalars S hS
  have hW' := h.generated_sublattice_restrict_scalars S' hS'
  rw [GaloisBasis.extension_sum_index_submodule, h.deg.reindex _ _ (int_102.GeneratedSublattice.sum_index_submodule hW hW'), h.deg.sum_index_submodule _ _ hW hW', add_div]

theorem statistic_reindex (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) :
    h.finite_model_statistic (S.map (reindexing_matrix L σ)) = h.finite_model_statistic S := by
  unfold finite_model_statistic
  have hm : derivation_frame_base_change h.b (reindexing_matrix L σ) = reindexing_matrix ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [GaloisBasis.reindexing_matrix_eq_inverse, GaloisBasis.reindexing_matrix_eq_inverse, GaloisBasis.base_change_complexity_select]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.generated_sublattice_restrict_scalars S hS)

theorem statistic_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (S : h.W.M.Sub κ) (hS : h.W.GeneratedSublattice S) :
    h.finite_model_statistic ((h.W.act.hom g).app κ S) = h.finite_model_statistic S := by
  unfold finite_model_statistic
  rw [h.eqv_mul_vec, h.deg.act g _ (h.generated_sublattice_restrict_scalars S hS)]

end Ext

end com_125.Field
