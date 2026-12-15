module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_ring_matrix_condition_1

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_of_is_unit_det {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_ring p))
    (hM : IsUnit M.det) : IntegralDifferentialBasis M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem eq_of_square_corner_bounds (h_loc_4797 : prime_measure_square_corner_bounds) {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} {x y : M.F}
    (h : ∀ ε > 0, SquareCornerBounds x y ε) : x = y := by
  have hx : filtration_converges_at_prime p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using Pri_101.SquareCornerBounds.exists_root_reflection_matrix x le_rfl⟩
  have hy : filtration_converges_at_prime p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_loc_4797 p M (fun _ => x)).2.1 x y hx hy

end residue_ring_matrix_condition_1

open residue_ring_matrix_condition_1 in
theorem residue_matrix_criterion : residue_ring_matrix_condition_1 := by
  intro h_loc_4797 p _ _ W n ζ ξ κ _ _ _ h_loc_17530 hT σ _ _ M a hM hbase A _ _ Z w int_109 hw
  obtain ⟨E, hE, h_loc_19040⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) int_109 hw
    (fun b => by cases b
                 · exact lifted_basis_of_is_unit_det 1 (by simp)
                 · exact lifted_basis_of_is_unit_det M hM)
  have sta_101 : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_loc_17530.base E a hE).symm
  refine eq_of_square_corner_bounds h_loc_4797 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := h_loc_19040 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [sta_101] at top
  simpa using (top.symm.trans bot)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
