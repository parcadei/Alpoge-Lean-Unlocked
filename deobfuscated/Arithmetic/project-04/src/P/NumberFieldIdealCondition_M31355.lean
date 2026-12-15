module
public import P.IsScalarMatrix_M39924
public import P.PadicValNormDifferentLe_M85366
public import P.LogLeRadicalFactorialBound_M96531

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open NumberField Module Real

theorem number_field_ideal_condition_8 : weierstrass_invariant_condition := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := log_le_radical_factorial_bound hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact padic_val_norm_different_le hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end Corollaries_1.SubspaceDegree
