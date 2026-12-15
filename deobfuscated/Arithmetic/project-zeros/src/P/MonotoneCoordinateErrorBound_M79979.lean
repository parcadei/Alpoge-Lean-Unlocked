module

public import P.SmallRangeSequence_M22798
import P.UniformizationRowSum_M01645
import P.PeriodUniformization_M53389
import P.PrimeFiltrationConstantBound_M68164
import P.SiegelUniformizationUnitShear_M44414

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantReduction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L)

def galois_binary_residue_family {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem monotone_coordinate_error_bound {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, nonnegative_function_family_bound n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → characteristic_locus → 𝓞 L}
    (hE : w.prime_power_approximation_1 P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (galois_binary_residue_family σ E i)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : siegel_uniformization_1 fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [FlatUltrafilterModel.con_100, dif_neg h7]
  change w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A (galois_binary_residue_family σ E) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E
  rw [FlatUltrafilterModel.prime_filtration_constant_bound _ P h7, FlatUltrafilterModel.prime_filtration_constant_bound _ P h7]
  congr 1
  have eva_108 : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = row_transvection (H T) (0, a) (1, a) σ := by
    intro T a h_loc_10277
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, row_transvection, h_loc_10277]
      · simp [H, row_transvection, Function.update_apply, h]
    · simp [H, row_transvection, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (siegel_uniformization_1 fun o i => H T i o) ∧
      Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A (fun o i => H T i o) = Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T h_loc_10277 ih =>
      rw [step T a h_loc_10277]
      refine ⟨com_125.ResidueIntegration_2.siegel_uniformization_unit_shear ih.1 (eva_108 a) σ, ?_⟩
      rw [← ih.2]
      have h_exists_120 : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have h_loc_20222 := Cone.witness_update_of_weight_le (w.exists_derivation_over_algebraic_extension.sys P h7) hA (eva_108 a) (0 : Fin 2) h_exists_120 1 σ ih.1
      rw [← h_loc_20222]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [row_transvection]
      · simp [row_transvection, Function.update_apply, hi]
  have szp_100 : galois_binary_residue_family σ E = H Finset.univ := by funext i o; simp [H, galois_binary_residue_family]
  rw [szp_100]
  exact (key Finset.univ).2

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantReduction
