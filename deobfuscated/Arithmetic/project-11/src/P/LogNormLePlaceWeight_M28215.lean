import P.Kappa30_M50334
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem log_norm_le_place_weight {N : ℕ} (T : Finset (FinitePlace K))
    (a : FinitePlace K → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      finite_place_weight_sum T a + Real.log (finite_place_finset_weight T) := by
  have eva_108 : ∀ v : FinitePlace K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun v => by
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot
    exact_mod_cast this
  unfold finite_place_weight_sum finite_place_finset_weight
  rw [Real.log_prod (s := T) (f := fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
    (fun v _ => eva_108 v), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hl : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by exact_mod_cast eva_108 v
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have e : ((∑ i, a v i : ℕ) : ℝ) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast this
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  calc ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      ≤ ((((∑ i, a v i) - 1 : ℕ) : ℝ) + 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_le_mul_of_nonneg_right e hl
    _ = _ := by ring

end ExplicitBounds_1.EffectiveSubspace_1
