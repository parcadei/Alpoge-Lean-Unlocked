module
public import P.PeriodUniformization_M74610
public import P.UniformizationOfVectorAction_M97003

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisPrimeMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
  {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)]

theorem conjugate_integer_translate (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (wed_100 : v ≤ P) :
    thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 integer_index_set.X (fun o => ((v : ℤ) : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o)) o ≠
      w.conjugate_integer_family 1 integer_index_set.X o + ((v : ℤ) : 𝓞 L) * w.conjugate_integer_family 1 (integer_index_set.U (.inr integer_index_set.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (GaloisMeasures_2.integer_coordinate_card_bound integer_index_set (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := integer_index_set.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := integer_index_set.index_bounds.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_mem_894 : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ h_le_1119, inv_mul_eq_div, le_div_iff₀ h_mem_894]
  push_cast
  have hQ : (0 : ℝ) ≤ Alg_100 (.inr integer_index_set.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * Alg_100 (.inr integer_index_set.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * Alg_100 (.inr integer_index_set.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * Alg_100 (.inr integer_index_set.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * Alg_100 (.inr integer_index_set.j) := by ring
    _ ≤ sc.T ^ c * Alg_100 (.inr integer_index_set.j) := by gcongr
    _ = Alg_100 (.inr integer_index_set.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end com_125.Field.Quantitative_1.GaloisPrimeMeasure
