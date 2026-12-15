module
public import P.AffineRatioCoverPointCoordinates_M24388
import Mathlib.Algebra.Order.Chebyshev

public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1
open UnitAddTorus MeasureTheory

private lemma continuous_torus_exp_sum (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (torus_exp_sum I a) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (mFourier _).continuous

private lemma integrable_torus_sum_eighth_power (I : Finset ℤ) (a : ℤ → ℂ) :
    Integrable fun t => ‖torus_exp_sum I a t‖ ^ 8 :=
  ((continuous_torus_exp_sum I a).norm.pow 8).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma torus_exp_sum_partition {J : ℕ} {I : Finset ℤ} {P : Fin J → Finset ℤ} (a : ℤ → ℂ)
    (hdisj : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (hsub : ∀ j, P j ⊆ I) (hcov : ∀ n ∈ I, ∃ j, n ∈ P j)
    (t : UnitAddTorus (Fin 2)) : torus_exp_sum I a t = ∑ j, torus_exp_sum (P j) a t := by
  classical
  have hI : I = Finset.univ.biUnion P := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨hcov n, fun ⟨j, hj⟩ => hsub j hj⟩
  have hpd : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint P :=
    fun j _ k _ hjk => hdisj j k hjk
  rw [hI]
  exact Finset.sum_biUnion hpd

private lemma norm_sum_pow_eight_le {J : ℕ} (z : Fin J → ℂ) :
    ‖∑ j, z j‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ‖z j‖ ^ 8 := by
  calc ‖∑ j, z j‖ ^ 8 ≤ (∑ j, ‖z j‖) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 8
    _ ≤ (J : ℝ) ^ 7 * ∑ j, ‖z j‖ ^ 8 := by
      simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun j => ‖z j‖)
        (fun j _ => norm_nonneg _) 7

theorem sum_of_scaled_parameter_values : bounded_arithmetic_data := by
  intro J I P a hdisj hsub hcov
  calc ∫ t, ‖torus_exp_sum I a t‖ ^ 8 ≤ ∫ t, (J : ℝ) ^ 7 * ∑ j, ‖torus_exp_sum (P j) a t‖ ^ 8 := by
        refine integral_mono (integrable_torus_sum_eighth_power I a) ?_ fun t => ?_
        · exact (integrable_finsetSum _ fun j _ => integrable_torus_sum_eighth_power (P j) a).const_mul _
        · rw [torus_exp_sum_partition a hdisj hsub hcov t]
          exact norm_sum_pow_eight_le _
    _ = (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖torus_exp_sum (P j) a t‖ ^ 8 := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_torus_sum_eighth_power (P j) a]

end w_arith.PolynomialMeasure_10.PrimeAverages_1
