module
public import P.GaloisScaleData_M64671
import P.HouseGaloisSmul_M34954
import P.IncidenceIntegerBound_M04893
import P.GaloisScaleResidueEstimate_M30108
import P.OnePointFactorNeZero_M98421
import P.PlaceBoundOutsideSmallException_M44868
import P.ExistsBoxApproximation_M60992
import P.ExtendedPairNormBound_M31533

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

open Classical in
theorem scaled_integer_avoidance_bound (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D)
    (h3 : 3 * τ ≤ h_arg_6757) (u : 𝓞 L)
    (hu : ∀ v, scaled_pair_sum • u ≠ ((cN v : ℤ) : 𝓞 L)) (h_loc_1774 : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : t ≤ pair_indexed_matrix) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : thi_100 (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ h_arg_6757 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_43 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, observable_relation (V (some γ)) Z) :
    ∃ y : w.W.M.F, is_bounded_integral_filtration y (ceil_sq_mul_sq pair_indexed_matrix T) ∧ dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
      k * galois_weight_sum n b j scaled_pair_sum A₀ t - 2 * residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.exi_107.matrix_action_weight (toF (weighted_incidence_operator (scaled_pair_sum • u))) y (ceil_sq_mul_sq pair_indexed_matrix T) := by
  have hT := hI.hT
  have hk := hI.hk
  have hundred_le_matrix_index := hI.hundred_le_matrix_index
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have adj_101 : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.quadratic_scale_le_radius, sq_nonneg (pair_indexed_matrix * T)]
  have hB0 : 0 ≤ B := le_trans (w.lie_word_height_nonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have h_mem_1318 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_loc_5487 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, h_mem_1318, h_loc_5487]
  have h_mem_1333 : Ari_102.PrimeLocalAnalysis.H Z ≤ 2 * T := by
    rw [int_109.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have det_eq_weight_two_minor : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [det_eq_weight_two_minor, hs0, hT]
  have h_loc_23778 : √(2 * T) ≤ T := by nlinarith only [det_eq_weight_two_minor, hs0, hT]
  have h_le_7456 : Ari_102.PrimeLocalAnalysis.H Z ≤ √(2 * T) ^ 2 := by rw [det_eq_weight_two_minor]; exact h_mem_1333
  have h_lt_624 : 0 < √(2 * T) * t := by positivity
  have exh_100 : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos h_lt_624
  have hceil : pair_indexed_matrix ^ 2 * T ^ 2 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := Nat.le_ceil _
  have h_loc_8890 : (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 by positivity)
    unfold ceil_sq_mul_sq
    linarith only [this, hI.quadratic_scale_le_radius]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [exh_100])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [det_eq_weight_two_minor]
    have h3 : t ^ 2 ≤ pair_indexed_matrix ^ 2 := by nlinarith only [ht, mem_base_of_mem_dvr_localizations]
    have h4 : 40 * pair_indexed_matrix ^ 2 * T + 3 ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have h_loc_10516 : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have submodule_independence : 3 ≤ pair_indexed_matrix ^ 2 := by nlinarith only [hundred_le_matrix_index]
      have := mul_le_mul_of_nonneg_left h_loc_10516 (sq_nonneg pair_indexed_matrix)
      nlinarith only [this, submodule_independence]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, h_loc_14963, -, h_loc_22316⟩ := exists_box_approximation w int_109.1 hσ h_le_7456 mem_base_of_mem_dvr_localizations hR₀
  have h_le_2434 : w.height_1 y ≤ R := by
    have h_loc_24386 : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.extension_set_of_finset * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.extension_size_le h_loc_24386
    have h2 : t * √(2 * T) ≤ pair_indexed_matrix * T := mul_le_mul ht h_loc_23778 hs0 (by linarith only [hundred_le_matrix_index])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (pair_indexed_matrix * T + pair_indexed_matrix + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) adj_101.le
    have h4 : T * (pair_indexed_matrix * T + pair_indexed_matrix + 1) ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have h_le_3099 : 0 ≤ pair_indexed_matrix * T := by nlinarith only [hT, hundred_le_matrix_index]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ pair_indexed_matrix by linarith only [hundred_le_matrix_index]) h_le_3099
      have hb : pair_indexed_matrix ≤ pair_indexed_matrix * T := by nlinarith only [hT, hundred_le_matrix_index]
      have hc : 1 ≤ pair_indexed_matrix * T := by nlinarith only [hT, hundred_le_matrix_index]
      have h_loc_20182 : pair_indexed_matrix * T + pair_indexed_matrix + 1 ≤ pair_indexed_matrix ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left h_loc_20182 adj_101.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.quadratic_scale_le_radius]
  have h_loc_2879 := GaloisDistributions.house_galois_smul scaled_pair_sum u
  obtain ⟨E₁, h_ne_zero_105, hlast, hz, h_loc_16840, h_le_1280, h_loc_10868, h_loc_16384⟩ := GaloisDistributions.parity_weight_estimate w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.exh_100 hI.extension_size_le h_ne_zero_817 hI.hΛ (scaled_pair_sum • u) hu (by rw [h_loc_2879]; exact h_loc_1774) y hyf hyI h_loc_8890 h_le_2434
  have h_loc_10072 : ∀ v, Real.log (1 + NumberField.house (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have log_height_linear_family := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((scaled_pair_sum • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [h_loc_2879, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, log_height_linear_family, hc0]
    calc Real.log (1 + NumberField.house (((scaled_pair_sum • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [h_loc_1774, hI.exh_100 v]
  have hcol := ω.holds_outside_small_exception_finset (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      place_bound_outside_small_exception w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (h_loc_10072 v)
  have h_loc_23652 := ω.holds_outside_small_exception_finset (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.outside_exceptional_primes v
  have h_loc_8990 : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have h_le_957 : 500 ≤ X := by rw [hX]; nlinarith only [matrix_comparison_of_local_data, hS]
    have h_le_169 : T ≤ X := by rw [hX]; nlinarith only [matrix_comparison_of_local_data, hS, hR1, hB0, hT]
    have h_loc_312 : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [matrix_comparison_of_local_data, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.lambda_pos]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have polynomial_relation_iff : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [h_le_169, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [h_ne_zero_817, h_le_169]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA polynomial_relation_iff (by positivity) (by positivity)
      exact mul_le_mul h_loc_312 hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have integral_polynomial_hypothesis_of_aux_conditions : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, integral_polynomial_hypothesis_of_aux_conditions, h_le_957]
    linarith only [h1, h2, hΛ]
  have h_loc_13512 : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, h_loc_16384, h0, h_loc_8990]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_loc_16384, h0, h_loc_8990]
  obtain ⟨P, h_loc_14536, ⟨⟨hinj, h_arg_8653⟩, h_loc_1800⟩, h_arg_1036⟩ :=
    indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hI.residue_injective_outside_exception h_loc_23652) hcol)
      (com_125.Field.Quantitative_1.vanishing_of_ratio_condition w ω hI.hω E₁).2) h_loc_13512
  obtain ⟨h_loc_18442, h_loc_13119⟩ := hI.exists_residue_coordinates P h_loc_14536
  have h_le_3985 : 0 ≤ e₁ := le_trans dist_nonneg (h_arg_8653 ⟨0, by omega⟩ (Finset.mem_univ _) h_loc_18442 h_loc_13119)
  have h_loc_4271 := GaloisDistributions.galois_scale_residue_estimate hI h3 h_loc_14536 h_loc_18442 h_loc_13119 hinj (fun v => h_arg_8653 v (Finset.mem_univ _) h_loc_18442 h_loc_13119) u
    (fun v => h_loc_1800 v (Finset.mem_univ _)) mem_base_of_mem_dvr_localizations ht Z int_109 hΘ κ hκ A₀ h_inj_43 hA E₁ h_ne_zero_105 hlast hz
    (by rw [h_le_1280]; exact h_loc_22316 P (hI.hω h_loc_14536)) h_arg_1036
  have h_loc_2252 : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, h_ne_zero_105, hI.hg]
  have hnc := com_125.extended_pair_norm_bound D E₁.toData_1 h_loc_2252 hz h_loc_16840 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (weighted_incidence_operator (scaled_pair_sum • u)) := by rw [E₁.cast, hlast]
  rw [hgl, h_le_1280, h_loc_10868] at hnc
  have hny : isi_100 y ≤ 3 + pair_indexed_matrix * √(2 * T) := by
    have hF0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.W Z) := MetricCone.matrix_norm_nonneg _
    have hF : isi_100 (witt_lift_matrix_condition w.W Z) ^ 2 = Ari_102.PrimeLocalAnalysis.H Z := local_value_sq_eq int_109.1
    have hFs : isi_100 (witt_lift_matrix_condition w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact h_mem_1333)
    have exc_101 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [mem_base_of_mem_dvr_localizations])
    have hn : isi_100 (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ pair_indexed_matrix * √(2 * T) := by
      rw [MetricCone.gauss_valuation_smul, exc_101]
      exact mul_le_mul ht hFs hF0 (by linarith only [hundred_le_matrix_index])
    have h_loc_16003 := dist_triangle y (t.toNNReal • witt_lift_matrix_condition w.W Z) 0
    simp only [isi_100] at h_loc_16003 hn ⊢
    linarith only [h_loc_16003, hn, h_loc_14963]
  have h_loc_2109 : 0 ≤ isi_100 y := MetricCone.matrix_norm_nonneg _
  have h_le_8775 : isi_100 y ^ 2 ≤ 18 + 4 * pair_indexed_matrix ^ 2 * T := by
    have h1 : isi_100 y ^ 2 ≤ (3 + pair_indexed_matrix * √(2 * T)) ^ 2 := pow_le_pow_left₀ h_loc_2109 hny 2
    have h2 : (3 + pair_indexed_matrix * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (pair_indexed_matrix ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - pair_indexed_matrix * √(2 * T))]
    rw [det_eq_weight_two_minor] at h2
    linarith only [h1, h2]
  have h_le_3592 : 0 ≤ residue_error_bound pair_indexed_matrix T h_arg_6757 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold residue_error_bound exists_uniform_approximation_exponent
    positivity
  have h_loc_23715 : 10 * pair_indexed_matrix ^ 2 * T + 1 ≤ residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold residue_count_bound
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * pair_indexed_matrix * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [h_le_3985]
      have : 0 ≤ pair_indexed_matrix := by linarith only [hundred_le_matrix_index]
      positivity
    linarith only [h_le_3592, this]
  have h_le_5528 : 10 ^ 6 ≤ pair_indexed_matrix ^ 2 * T := by nlinarith only [hundred_le_matrix_index, hT]
  have hD : isi_100 ((E₁.h w.W.mass).exi_113 ((0 : L), (1 : L))) ^ 2 = isi_100 (E₁.toData_1.exi_107.exi_113 ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (isi_100 ((E₁.h w.W.mass).exi_113 ((0 : L), (1 : L))) ^ 2 - isi_100 (D.exi_107.exi_113 ((0 : L), (1 : L))) ^ 2) / 2 -
      isi_100 y ^ 2 ≤ D.exi_107.matrix_action_weight (toF (weighted_incidence_operator (scaled_pair_sum • u))) y (ceil_sq_mul_sq pair_indexed_matrix T) := hnc
  have hG : 2 * k * galois_weight_sum n b j scaled_pair_sum A₀ t - residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      isi_100 ((E₁.h w.W.mass).exi_113 ((0 : L), (1 : L))) ^ 2 - isi_100 (D.exi_107.exi_113 ((0 : L), (1 : L))) ^ 2 := h_loc_4271
  refine ⟨y, hyI, h_loc_14963, ?_⟩
  linarith only [hG, hA, h_le_8775, h_loc_23715, h_le_5528]

end com_125.Field.Quantitative_1
