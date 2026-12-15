module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DegreeBoundOfCoordinatesMem_M44989

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration.GaloisMeasure_6
open Ari_102

namespace GaloisRestriction_1

def swap_last_factors (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section h_arg_6051
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem base_change_complexity_select {κ ι : Type} (f : κ → ι) : derivation_frame_base_change b (complexity_select_option L f) = complexity_select_option ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [derivation_frame_base_change, complexity_select_option, hi, hc]

theorem reindexing_matrix_eq_inverse (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : reindexing_matrix R e = complexity_select_option R e.symm := by
  ext k i
  unfold reindexing_matrix complexity_select_option
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end h_arg_6051

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem step_inf_eq_inf_step {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).exi_108 t = s.inf fun j => (X j).exi_108 t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, int_102.Sub.comap_inf_1, ih]

theorem weighted_product_coordinate_map_1 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (int_102.Sub.wei_100 A) = DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes (swap_last_factors κ h.D J) (int_102.Sub.wei_100 fun j => h.e κ (A j)) := by
  have polynomial_criterion_of_level_bounds : complexity_select_option ℚ ⇑(swap_last_factors κ h.D J).symm * complexity_select_option ℚ ⇑(swap_last_factors κ h.D J) = 1 := by
    rw [selection_matrix_mul_1, show (⇑(swap_last_factors κ h.D J) ∘ ⇑(swap_last_factors κ h.D J).symm) = id from
      funext (swap_last_factors κ h.D J).apply_symm_apply, selection_complexity_id]
  have hst : complexity_select_option ℚ ⇑(swap_last_factors κ h.D J) * complexity_select_option ℚ ⇑(swap_last_factors κ h.D J).symm = 1 := by
    rw [selection_matrix_mul_1, show (⇑(swap_last_factors κ h.D J).symm ∘ ⇑(swap_last_factors κ h.D J)) = id from
      funext (swap_last_factors κ h.D J).symm_apply_apply, selection_complexity_id]
  show _ = int_102.Sub.map (reindexing_matrix ℚ (swap_last_factors κ h.D J)) (int_102.Sub.wei_100 fun j => h.e κ (A j))
  rw [int_102.Sub.coordinate_product_eq_inf A, map_finset_inf, reindexing_matrix_eq_inverse, int_102.Sub.map_eq_comap_of_inverse_2 polynomial_criterion_of_level_bounds hst,
    int_102.Sub.coordinate_product_eq_inf (fun j => h.e κ (A j)), step_inf_eq_inf_step]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).exi_108 (complexity_select_option L fun i => (i, j))) = _
  rw [h.matrix_subspace_compatibility, base_change_complexity_select, int_102.Sub.matrix_pullback_comp, selection_matrix_mul_1]
  rfl

end GaloisRestriction_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem generated_sublattice_weighted_product_1 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.GeneratedSublattice (A j)) : h.W.GeneratedSublattice (int_102.Sub.wei_100 A) :=
  int_102.GeneratedSublattice.wei_100 hA

theorem statistic_product_eq_sum {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.GeneratedSublattice (A j)) : h.finite_model_statistic (int_102.Sub.wei_100 A) = ∑ j, h.finite_model_statistic (A j) := by
  have hw : ∀ j, h.A.GeneratedSublattice (h.e κ (A j)) := fun j => h.generated_sublattice_restrict_scalars (A j) (hA j)
  unfold Ext.finite_model_statistic
  rw [GaloisRestriction_1.weighted_product_coordinate_map_1 h.toExt A, h.deg.reindex _ _ (int_102.GeneratedSublattice.wei_100 hw), h.deg.degree_product_eq_sum hw, Finset.sum_div]

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration.GaloisMeasure_6
