module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ExistsPrimeIdealFamily_M96829
public import P.ExistsCompatiblePrimePowerReductions_M88785

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

theorem exists_uniform_ultrafilter_parameters (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : FlatUltrafilterModel L, C ≤ w.extension_set_of_finset → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (Y : ℕ), w'.toMaskedCoefficientBounds = w.toMaskedCoefficientBounds ∧ w'.extension_set_of_finset = w.extension_set_of_finset ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.parameter_size_condition ω Y ζ ∧ ω.BoundedFiltration Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, exi_115⟩ := com_125.exists_prime_ideal_family L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have h_le_3670 : C₀ ≤ w.extension_set_of_finset := (le_max_left _ _).trans hw
  have h_loc_1683 : (m₀ : ℝ) ≤ w.extension_set_of_finset := (le_max_right _ _).trans hw
  have h_loc_22611 : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [exi_115, h_loc_22611, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 h_le_3679
  obtain ⟨Y, S, 𝔞, H, 𝔓, h_loc_9271, h_loc_2708, h_loc_22842, extended_function_family, h_loc_18941⟩ := hx ζ hζ1 h_le_3679
  obtain ⟨-, h_arg_1730, -, hdvd, h_loc_6245, hS⟩ := extended_function_family
  have prime_measure_eq_1 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have h_lt_228 : (7 : ℝ) ≤ Y := h7.trans h_loc_9271
  have h_mem_1528 : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have h_le_1925 : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have h_lt_213 : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos prime_measure_eq_1 _) h_mem_1528
  have h_lt_1291 : 0 < Λ := by
    rw [h_le_1925]
    exact lt_of_lt_of_le (div_pos hnum hC₀) h_loc_18941
  have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : indexed_polynomial_family_parameter_condition :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      lambda_pos := h_lt_1291
      seven_le_mem := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (exh_100 P) h_lt_1291.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      sum_fiber_eq_sum_sigma := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_lt_1291.ne']
      weighted_value_le_log_bound := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have h_loc_2874 : ∀ P ∈ (↑S' : Set Nat.Primes), Num_100 L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have h_loc_14536 := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨prime_power_window_of_exceptional h_loc_14536.1, h_loc_14536.2.2.2.1.1, abs_norm_eq_of_exceptional_prime h_loc_14536.1 h_loc_14536.2.2.2.1⟩
  refine ⟨w.flat_model_of_prime_ideals (↑S') (fun P => 𝔓 (P : ℕ)) h_loc_2874, ω, Y, rfl, rfl, rfl, h_loc_9271, h_loc_2708, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.flat_model_of_prime_ideals (↑S') (fun P => 𝔓 (P : ℕ)) h_loc_2874).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.flat_model_of_prime_ideals (↑S') (fun P => 𝔓 (P : ℕ)) h_loc_2874).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, h_loc_1683, h_arg_1730, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := h_loc_6245 φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right h_le_3670 hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right h_le_3670 (Real.rpow_nonneg h_mem_1528.le _))
    · intro P hP
      have h_loc_14536 := hS _ ((hmem P).1 hP)
      have h_mem_368 : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := h_loc_14536.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.reduction_eq_zero_iff_mem_prime_power _ _ h_loc_2874 h_mem_368, pow_one]
        exact h_loc_14536.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.reduction_eq_zero_iff_mem_prime_power _ _ h_loc_2874 h_mem_368, pow_one]
        exact hu1
      · rw [Ne, w.reduction_eq_zero_iff_mem_prime_power _ _ h_loc_2874 h_mem_368]
        exact hu2
  · intro P hP
    have h_loc_14536 := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h_loc_14536.2.1
    refine ⟨h1.le, h_loc_14536.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [h_le_1925]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans h_loc_18941

end com_125.Field.Quantitative_1
