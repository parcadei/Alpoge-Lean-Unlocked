module

public import P.PrimePowerSumEqSumComponents_M87564

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_embedding_eq_cast (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} (hn : 1 ≤ n) (a : 𝓞 L) :
    w.ι P hP a = (((w.pow_100 P n a).val : ℕ) : prime_field_alg_closure P) := by
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.power_basis_bound_compatibility hP (j := 1) hn a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.residue_embedding_eq_cast_1 P hP a, ← w.prime_power_sum_eq_sum_components hP, ← h1, ZMod.val_natCast, pow_one]
  exact (CharP.natCast_eq_natCast (prime_field_alg_closure P) (P : ℕ)).2 (Nat.mod_modEq _ _)

theorem eventually_prime_progression_bound {ϖ : 𝓞 L} (ind_103 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound), C ≤ ((P : ℕ) : ℝ) →
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → w.ι P hP (τ • ϖ) ≠ (v : prime_field_alg_closure P) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ v ∈ Finset.Icc (1 : ℤ) 3,
      ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ), by positivity, ?_⟩
  intro w P hP hC τ v hv1 h_le_6051 heq
  have h0 : w.ι P hP (τ • ϖ - (v : 𝓞 L)) = 0 := by rw [map_sub, map_intCast, heq, sub_self]
  have hdvd := w.prime_dvd_norm_of_reduction_zero hP ((w.iota_eq_zero_iff_power_basis_different_bound hP _).1 h0)
  have eva_108 : Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L)) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff, sub_eq_zero]
    exact ind_103 τ v hv1 h_le_6051
  have hle : (P : ℕ) ≤ (Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 eva_108) (Int.natCast_dvd.1 hdvd)
  have h_loc_5629 : ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) ≤ ∑ τ' : L ≃ₐ[ℚ] L,
      ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ) := by
    calc ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ)
        ≤ ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' : ℤ => ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
            (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨hv1, h_le_6051⟩)
      _ ≤ _ := Finset.single_le_sum
          (f := fun τ' : L ≃ₐ[ℚ] L => ∑ v' ∈ Finset.Icc (1 : ℤ) 3,
            ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ τ)
  have hle_118 : ((P : ℕ) : ℝ) ≤ ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) := by exact_mod_cast hle
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
