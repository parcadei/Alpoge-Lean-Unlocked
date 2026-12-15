module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867

@[expose] public section

open scoped NNReal
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3

namespace row_add_invariance_criterion

def elementary_matrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_elementary_matrix {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (elementary_matrix α γ c).det = 1 := by
  have height_bihomogeneous_le : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold elementary_matrix
  rw [height_bihomogeneous_le α, height_bihomogeneous_le γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem update_row_eq_elementary_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = elementary_matrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [elementary_matrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end row_add_invariance_criterion

theorem modular_rank_estimate : row_add_invariance_criterion := by
  intro hN h_loc_6413 hSB p _ _ W n ζ ξ κ hn hp hex h_loc_17530 hT hU A σ _ _ _ _ Z w a α γ i χ eva_108 int_109 hw h_loc_9611
  rw [row_add_invariance_criterion.update_row_eq_elementary_mul]
  refine h_loc_6413 hN p W n ζ ξ κ hn hp hex h_loc_17530 hT (row_add_invariance_criterion.elementary_matrix α γ ((p : witt_vector_ring p) ^ i * χ)) a ?_ ?_ Z w int_109 hw
  · rw [row_add_invariance_criterion.det_elementary_matrix eva_108]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_loc_17530 hT hU E a α γ i χ eva_108 hE h_loc_9611

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
