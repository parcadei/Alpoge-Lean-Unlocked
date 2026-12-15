module

public import P.SquareCornerBounds_M67794
public import P.SiegelPrimePowerEstimate_M51423
import P.SignOrderSmulOfBounds_M65160
import P.MatrixFactorZero_M50049
import P.ExistsIntegralReindexing_M68406
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_power_uniformization_estimate_1 (w : FlatUltrafilterModel L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, nonnegative_function_family_bound n (b β)) (hc : ∀ β, nonnegative_function_family_bound n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      galois_residue_profile w P n (fun β i => (a • sign_order_of_bounds r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    finite_point_modification (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z
        (((u.val : ℕ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      galois_residue_profile w P n (fun β i => ((3 * a) • sign_order_of_profiles r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_loc_21124 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift (-s) (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift s V) = V := by
    intro s V
    simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift]
    rw [Matrix.mulVec_mulVec, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.matrix_family_mul, neg_add_cancel, ExtendedRiemannHypothesis_1.PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]
  have h_loc_15438 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift s (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift (-s) V) = V := by
    intro s V
    have := h_loc_21124 (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (h_loc_21124 s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (h_loc_15438 s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let h_loc_12029 : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have int_109 : siegel_uniformization_1 (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE eZ
  have twisted_real_part_cosine_bound : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, nonnegative_function_family_bound n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      galois_residue_profile w P n T (fun _ => s) E =
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : siegel_uniformization_1 fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE (eT s)
    rw [← com_125.FlatUltrafilterModel.prime_weights_reindex w.exists_derivation_over_algebraic_extension P n h_loc_12029 (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => ExtendedRiemannHypothesis_1.PrimeMeasureTheory.exists_unique_power_series_lift s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, nonnegative_function_family_bound n ((a • sign_order_of_bounds r (b β) (c β)) i) := fun β i =>
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1.sign_order_smul_of_bounds a (hb β) (hc β) i
  have hK2 : ∀ β i, nonnegative_function_family_bound n (((3 * a) • sign_order_of_profiles r a (b β) (c β)) i) := fun β i =>
    ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1.sign_order_of_binary_support ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := siegel_prime_power_estimate w.exists_derivation_over_algebraic_extension P h7 hn hrp int_109 ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (twisted_real_part_cosine_bound _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : prime_field_alg_closure P)) = ((u.val : ℕ) : prime_field_alg_closure P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [twisted_real_part_cosine_bound _ hK2 u]
  exact key

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
