import P.NumberFieldMeasureHypothesis_M92620

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102

namespace has_finite_prime_support

theorem relative_rank_decomposition {T : Closed_1} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_right_1 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.rel_sup_right_1 Y W,
    sup_comm X W, T.rel_sup_left_of_le (le_sup_right : W ≤ Y ⊔ W) X]

end has_finite_prime_support

theorem finite_prime_support : has_finite_prime_support := by
  intro A ℓ a U U' ha
  have hY : A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ≤ A.B.disjoint_average_norm_dist_bounds ℓ U := (A.B.disjoint_average_norm_dist_bounds ℓ).mono inf_le_left
  have hY' : A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ≤ A.B.disjoint_average_norm_dist_bounds ℓ U' := (A.B.disjoint_average_norm_dist_bounds ℓ).mono inf_le_right
  have split := has_finite_prime_support.relative_rank_decomposition hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.exi_101 ℓ).T.o)
  rw [A.B.scalar_test_bound ℓ a U ha, A.B.scalar_test_bound ℓ a _ ha] at split
  have finite : (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U)
      (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.exi_101 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (Fin_101.subspace_measure_nonneg_1 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (Fin_101.subspace_measure_nonneg_1 _))] at real
  calc A.B.prime_submodule_distance ℓ a U U'
      ≤ ((A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U)
          (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.exi_101 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.exi_101 ℓ).T.rel_antitone_right_1 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * Con_101.rel U U' := by
        rw [Con_101.rel, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, mul_sub]
        linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
