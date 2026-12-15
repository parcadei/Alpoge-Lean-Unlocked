module
public import P.DistLeOfRareResidueError_M33057
public import P.PrimePowerSumEqSumComponents_M87564

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem conjugate_difference_is_unit (ϖ : 𝓞 L) (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : FlatUltrafilterModel L, ∀ P : Nat.Primes, P ∈ w.GermExpressionBound → C ≤ ((P : ℕ) : ℝ) → ∀ n : ℕ,
      ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → IsUnit (w.pow_100 P n (τ • ϖ) - w.pow_100 P n (τ' • ϖ)) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ), ?_, ?_⟩
  · have h : 0 ≤ ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := by
      positivity
    linarith
  intro w P hP hC n τ τ' eva_108
  rw [← map_sub]
  set x : 𝓞 L := τ • ϖ - τ' • ϖ with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 (hconj τ τ' eva_108)
  have lie_103 : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have h_loc_19165 : ((Algebra.norm ℤ x).natAbs : ℝ) < ((P : ℕ) : ℝ) := by
    have combine_arithmetic_bounds := Finset.single_le_sum (f := fun τ'' : L ≃ₐ[ℚ] L => ((Algebra.norm ℤ (τ • ϖ - τ'' • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ')
    have hout := Finset.single_le_sum
      (f := fun τ'' : L ≃ₐ[ℚ] L => ∑ h_arg_9997 : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ'' • ϖ - h_arg_9997 • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ)
    have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) ≤
        ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := combine_arithmetic_bounds.trans hout
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · by_contra h_loc_6260
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hdvd := PrimeDivisorBounds.prime_dvd_val_of_not_unit P n _ h_loc_6260
    have h1 : w.pow_100 P 1 x = 0 := by
      rw [← w.power_basis_bound_compatibility hP hn x, ← ZMod.natCast_zmod_val (w.pow_100 P n x), map_natCast]
      exact (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) _).2 (by rw [pow_one]; exact hdvd)
    have hd := w.prime_dvd_norm_of_reduction_zero hP h1
    have hle : (P : ℕ) ≤ (Algebra.norm ℤ x).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 lie_103) (Int.natCast_dvd.1 hd)
    have hle' : ((P : ℕ) : ℝ) ≤ (Algebra.norm ℤ x).natAbs := by exact_mod_cast hle
    linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2
