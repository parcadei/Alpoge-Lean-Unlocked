module

public import P.FiniteMatrixCondition_M52442
public import P.ExistsRootReflectionMatrix_M22305
public import P.PrimePowerLiftConditionReindex_M74183
public import P.SquareCornerBounds_M94311
public import P.EtaleSolutionProductRatio_M96269
public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.PrimeLocalAnalysis ExtendedRiemannHypothesis_1.PrimeReduction_3

private theorem map_int_transvection {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def coordinate_shear_equiv {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem modular_matrix_estimate : translated_frame_transvection_condition := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x int_109 hL
  have hE : siegel_uniformization_1 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => coordinate_shear_equiv hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← map_int_transvection]
      rfl
    rw [key]
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 _
  have local_valuation_transfer_of_variable_family : ∀ y, Pri_101.induced_element_map (Fin_101.is_measure_preserving.analytic_at_matrix_of W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨int_102.Hom.analytic_at_matrix_of _, int_102.Hom.analytic_at_matrix_of _, Fin_101.is_measure_preserving.analytic_at_matrix_of _, Fin_101.is_measure_preserving.analytic_at_matrix_of _,
    fun y => by rw [local_valuation_transfer_of_variable_family, local_valuation_transfer_of_variable_family], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) int_109 hE (hL i)
  rw [map_int_transvection] at hp
  rw [local_valuation_transfer_of_variable_family]
  convert Pri_101.SquareCornerBounds.exists_root_reflection_matrix (ξ Z (L i * Matrix.transvection a b (c : witt_vector_ring p)) (x i)) hε.le using 2

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
