module
public import P.NonnegativeFamilyBoundZero_M75994
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.EvalWeightedHomogeneousScale_M55214

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private lemma family_bound_add_three {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b)
    (hc : nonnegative_function_family_bound n c) : nonnegative_function_family_bound n (a + b + c) := by
  obtain ⟨map_tensor_action_1, ⟨Dua_101, h_le_6021⟩, adjoin_bound_of_polynomial_relation, norm_sub_real_le_one_add_im⟩ := ha
  obtain ⟨combine_algebra_blocks, ⟨block_fractional_action, h_loc_7283⟩, pulled_back_operator_condition, analytic_action_of_algebraic_data⟩ := hb
  obtain ⟨com_124, ⟨Int_101, hBc⟩, bounded_polynomial_projection, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨Dua_101 + block_fractional_action + Int_101, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((map_tensor_action_1 m).add (combine_algebra_blocks m)).add (com_124 m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (h_le_6021 m μ) (h_loc_7283 m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (adjoin_bound_of_polynomial_relation m μ) (pulled_back_operator_condition m μ)) (bounded_polynomial_projection m μ)
  · simp [norm_sub_real_le_one_add_im m hm, analytic_action_of_algebraic_data m hm, zc m hm]

theorem FlatUltrafilterModel.BaseChangeCompatibility.prime_weight_triple_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (h_loc_15316 : w.EncodingSizeBounds ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, nonnegative_function_family_bound n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (h_loc_708 : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (h_le_5059 : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.BaseChangeCompatibility ω S n a₁ β q B₁ e₁) (h₂ : w.BaseChangeCompatibility ω S n a₂ β q B₂ e₂) (h₃ : w.BaseChangeCompatibility ω S n a₃ β q B₃ e₃) :
    w.BaseChangeCompatibility ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases eva_108 : Nonempty σ
  · obtain ⟨α₀⟩ := eva_108
    have exists_normalized_moment_derivative : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast exists_normalized_moment_derivative
    have exh_100 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, h_loc_3991⟩ := h_loc_15316 α₀
      have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have hlo_200 : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg tangent_size_one_of_height_axioms
      have h_loc_5769 : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have h_le_1176 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.seven_le_mem P hP
      have h_lt_117 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := h_loc_3991 P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) h_mem_1963
        _ ≤ S := h_loc_5769
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have h_loc_23528 := hst a₁ (by simp)
    have h_loc_4424 := hst a₂ (by simp)
    have h_loc_6532 := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : prime_family_estimate ω S n a₁ := ⟨fun P hP => ⟨h_loc_23528 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, exh_100⟩
    have hS₂ : prime_family_estimate ω S n a₂ := ⟨fun P hP => ⟨h_loc_4424 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, exh_100⟩
    have h_loc_18089 : prime_family_estimate ω S n a₃ := ⟨fun P hP => ⟨h_loc_6532 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, exh_100⟩
    have h_mem_2445 : prime_family_estimate ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => family_bound_add_three (h_loc_23528 P hP α) (h_loc_4424 P hP α) (h_loc_6532 P hP α), hle P⟩, hcard, exh_100⟩
    have h_loc_16862 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have h_loc_18543 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have h_mem_570 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have h_loc_23704 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := FlatUltrafilterModel.BaseChangeCompatibility.pol_100 (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [h_loc_16862]; exact h_mem_2445) h_loc_15316 (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [h_loc_18543]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [h_loc_16862, h_loc_18543, h_mem_570] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have h_loc_14297 := FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds hreg h_mem_2445 hσ h_loc_15316 (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have h_loc_24996 : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [h_loc_24996] at h_loc_14297
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (h_loc_14297 X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at eva_108
    intro X hX
    have sum_compl_coordinates_nonneg : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.prime_weight_estimate_1 ω S n b (fun α o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, eq_zero_of_rat_mul_integral, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (eq_zero_of_rat_mul_integral P)) hfe
    have h2 := sum_compl_coordinates_nonneg (h₂ X hX)
    have h3 := sum_compl_coordinates_nonneg (h₃ X hX)
    have h_loc_24996 : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [h_loc_24996]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end com_125.Field.Quantitative_1
