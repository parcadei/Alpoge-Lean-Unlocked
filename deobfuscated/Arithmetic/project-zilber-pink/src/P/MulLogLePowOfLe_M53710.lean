module
public import P.UltrafilterGaloisBounds_M67883
public import P.PrimeLeScale_M83041

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.LocalVolumeBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ten_mul_pow_le {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have ten_101 : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have h_loc_10516 : 0 ≤ T * T := by positivity
    nlinarith
  have hlo_156 : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_mem_1528 : 0 ≤ Y ^ n := by linarith
  have tan_101 : 0 ≤ q := le_trans (mul_nonneg h_mem_1528 (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem power_product_le_modulus {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (h_le_296 : 1 ≤ Γ)
    (h_loc_25114 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h_lt_102 : 0 < Γ ^ j := pow_pos (by linarith) _
  have h_le_4151 : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) h_loc_25114 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h_le_3485 : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) h_loc_25114 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have number_field_polynomial_4 : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have double_block_equiv_1 : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have h_loc_1940 : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have specialize_rename_eq_aeval : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) h_loc_1940
    exact h2.trans h1
  have h_mem_1528 : 0 ≤ Y ^ n := by linarith
  have shifted_commutator_sandwich_eq_zero : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA h_le_4151 h_lt_102.le (mul_nonneg h_mem_1528 (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have mul_106 : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h_le_3485 h_le_4151 h_lt_102.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := double_block_equiv_1
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left h_loc_1940 hY
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key h_lt_102

theorem mul_log_le_pow_of_le {d T : ℝ} {sd q : ℕ} (has_matrix_derivative_at_ratio : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have h_le_8576 : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have exh_100 : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left exh_100 has_matrix_derivative_at_ratio]

theorem exists_height_scale_threshold (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : RationalUltrascale, ultrascale_ball_condition_1 w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (local_coordinate_family κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ Θ _ _ X V Ps s h h_loc_3603 sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, h_arg_8999, h_le_6179, _, _, _, _⟩, _, _, extension_size_le⟩ := h.log_terms_le_fractional_powers
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_arg_8999
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_le_6472 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [eva_108, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have h_loc_13118 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_loc_9836 : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans extension_size_le
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_lt_1085
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have h_loc_20291 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.log_bound_eq
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => ten_mul_pow_le h_loc_22210 h_le_1699 h_loc_24193 has_matrix_derivative_at_ratio (by omega) sc.one_le_parameter h_loc_13118 (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ place_index p.1 := (p.1.1.P).2.two_le
    have h_le_7061 : ((place_index p.1 : ℕ) : ℝ) ≤ sc.T := h.prime_le_scale p.1 p.2
    have hX1 : 1 < ball_scale_1 g sc.T := by
      unfold ball_scale_1
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨h_arg_1110, h_arg_7713, -⟩ := discretization_index_spec hP2 hX1
    have h_le_296 : (1 : ℝ) ≤ discretization_index (place_index p.1) (ball_scale_1 g sc.T) := le_trans hX1.le h_arg_1110
    have h_loc_25114 : (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have h_loc_17789 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_1699
      have h1 : ((place_index p.1 : ℕ) : ℝ) * ball_scale_1 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold ball_scale_1
        exact mul_le_mul_of_nonneg_right (h_le_7061.trans h_loc_17789) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : ball_index_weight (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        scale_discretization_index (place_index p.1) (ball_scale_1 g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := discretization_power_mul_le (place_index p.1) (ball_scale_1 g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (scale_index (place_index p.1) (ball_scale_1 g sc.T) sc.n : ℝ) =
        (discretization_index (place_index p.1) (ball_scale_1 g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [scale_index]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have h_le_1858 : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ h_le_1699 (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left h_le_1858 (by linarith)
      push_cast at hb2
      exact power_product_le_modulus hB h_loc_13118 h_le_296 h_loc_25114 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : scale_discretization_index (place_index p.1) (ball_scale_1 g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < discretization_index (place_index p.1) (ball_scale_1 g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos h_le_296)
        have : 1 ≤ discretization_index (place_index p.1) (ball_scale_1 g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact mul_log_le_pow_of_le has_matrix_derivative_at_ratio hle (h_loc_3603 α) pol_110
  · have h_loc_19907 : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_left₀ (by norm_num) h_loc_9836 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith
      have h1 : w.extension_set_of_finset = (w.extension_set_of_finset ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := hdc
        _ = (w.extension_set_of_finset ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) extension_size_le (by norm_num)
    rw [h_loc_20291, hcf]
    exact h.finrank_mul_card_coordinates_le h_loc_19907 hdr hn
  · rw [h_loc_20291]; exact h_loc_24193

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.LocalVolumeBounds
