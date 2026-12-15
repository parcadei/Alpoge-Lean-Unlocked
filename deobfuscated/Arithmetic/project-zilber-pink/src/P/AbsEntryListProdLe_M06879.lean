module
public import P.ExistsRelationWithNonzeroConstant_M11504
public import P.PowLeMajorant_M66229
public import P.TangentMinorCrossIdentity_M83340
import P.EventuallyTransferToAlgClosedFields_M36592

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidues_6
open number_field_zeta_condition number_field_zeta_condition.scale_lift_block_sum_laws PrimeLocalAnalysis

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (complex_coordinates : η < 1 / 4)
include hη complex_coordinates

theorem abs_entry_list_prod_le : det_scaled_evaluations_eq_smul η ≤ η := by
  linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η), ResidueIntegration_1.exp_step_le_one_add hη complex_coordinates]

theorem lower_scale_gap_bound (hx : 0 < x) : lo η x * det_scaled_evaluations_eq_smul η ≤ specialize_at_vanishing_parameter η x - lo η x := by
  have ratio : specialize_at_vanishing_parameter η x = lo η x * Real.exp (det_scaled_evaluations_eq_smul η) := by
    rw [det_scaled_evaluations_eq_smul, Real.exp_log (div_pos (by linarith) (by linarith)), lo, specialize_at_vanishing_parameter, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (det_scaled_evaluations_eq_smul η)) (ResidueIntegration_1.lo_pos_and_le complex_coordinates hx).le]

theorem exp_factor_le_scale_sq (hx : 0 < x) : specialize_at_vanishing_parameter η x ≤ (1 + η) * lo η x := by
  rw [specialize_at_vanishing_parameter, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem half_square_difference_le (hx : 0 < x) : lo η x ^ 2 * det_scaled_evaluations_eq_smul η ≤ (specialize_at_vanishing_parameter η x ^ 2 - lo η x ^ 2) / 2 ∧
    (specialize_at_vanishing_parameter η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * det_scaled_evaluations_eq_smul η) := by
  have a₀ := ResidueIntegration_1.lo_pos_and_le complex_coordinates hx
  have h₁ := lower_scale_gap_bound hη complex_coordinates hx
  have h₂ := ResidueIntegration_1.interval_width_le hη complex_coordinates hx
  have h₃ := exp_factor_le_scale_sq hη complex_coordinates hx
  have s₀ := ResidueIntegration_1.lo_le_specialization hη hx
  have w₀ := ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (specialize_at_vanishing_parameter η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ specialize_at_vanishing_parameter η x + lo η x),
      mul_le_mul_of_nonneg_left (show specialize_at_vanishing_parameter η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * det_scaled_evaluations_eq_smul η)]

theorem weighted_sum_two_sided_bound (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * det_scaled_evaluations_eq_smul η ≤ finite_set_scale η Λ ∧
      finite_set_scale η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * det_scaled_evaluations_eq_smul η := by
  rw [finite_set_scale, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lower_scale_gap_bound hη complex_coordinates (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (ResidueIntegration_1.interval_width_le hη complex_coordinates (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem finite_spectrum_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * det_scaled_evaluations_eq_smul η ≤ finite_spectrum_bound η Λ ∧
      finite_spectrum_bound η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * det_scaled_evaluations_eq_smul η := by
  rw [finite_spectrum_bound, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (half_square_difference_le hη complex_coordinates (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (half_square_difference_le hη complex_coordinates (hΛ l hl)).2⟩

end Windows

theorem tendsto_ratio_of_twisted_power {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + weight_pairing_of_twisted_conjugacy J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + weight_pairing_of_twisted_conjugacy J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add scale_lift_block_sum_laws.weight_pairing_tendsto_zero).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J blo_104 => div_le_div_of_nonneg_right blo_104.1 (hl J)
  · exact h.mono fun J blo_104 => (div_le_div_of_nonneg_right blo_104.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (complex_coordinates : η < 1 / 4)
include h0 h1 hη complex_coordinates

theorem finite_evaluation_bound_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (finite_evaluation_bound θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := abs_weighted_sum_error_le h0 h1 hη complex_coordinates hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem evaluation_sets_subset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ finite_evaluation_bound θ η L, exists_group_factorization η l ⊆ ima_100 p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := evaluation_index_bounds h0 h1 hη complex_coordinates (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem card_mul_weight_le_two : (finite_evaluation_bound θ η L).card * det_scaled_evaluations_eq_smul η ≤ 2 := by
  exact (mul_le_mul (evaluation_card_le h0 h1 hη complex_coordinates) (abs_entry_list_prod_le hη complex_coordinates) (ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure IndependentSumNormalForm {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : IndependentSum W n) : Prop where
  moment_bounds_of_normalization : IndependentSumAdditivity ζ' (finite_spectrum_bound η Λ) (finite_set_scale η Λ) lam
  exact : BlockNormalForm ζ' (finite_spectrum_bound η Λ)
  mab_100 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem IndependentSumNormalForm.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ coordinate_values ξ : IndependentSum W n} (h : IndependentSumNormalForm η Λ lam ζ' ζ) (e' : @coordinate_values = @ζ')
    (e : @ξ = @ζ) : IndependentSumNormalForm η Λ lam coordinate_values ξ := by
  subst e' e
  exact h

theorem spectrum_bound_of_card_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : NormalizedMomentBounds W n η Λ} (h : moment_admissibility 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p) (card : Λ.card * det_scaled_evaluations_eq_smul η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) : ∃ ζ', IndependentSumNormalForm η Λ lam ζ' (tendsto_centered_value_log 𝒥) := by
  obtain ⟨ζ, zeta, exact, mab_100⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := mab_100 E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem moment_admissibility_bound {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}
    (hB : normalized_moment_condition d fun p _ _ _ 𝒥 => moment_admissibility (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) (Λ J) (scale_index_1 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => frequency_weight_1 J (Λ J) / scale_index_1 b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, h_mem_2364, h_ne_zero_1195⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b h_ne_zero_1195
  have hb : b ≠ 0 := by omega
  have fil_101 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [eventually_log_pow_le_rpow_1 b one_pos, eventually_ge_atTop (2 : ℝ)] with J h blo_104
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := IndependentSum (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, IndependentSum]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), PrimeSumParameters_1 d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) (Λ J) (scale_index_1 b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, fil_101, (scale_lift_block_sum_laws.weight_pairing_tendsto_zero.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (tendsto_log_prime_ratio_zero hb).eventually_ge_atTop 27, below]
      with J blo_104 h3 hs h_loc_8971 hp
    obtain ⟨eta_pos, eta_lt_quarter⟩ := weight_pairing_bounds h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := evaluation_index_bounds h0 h1 eta_pos eta_lt_quarter hL
    obtain ⟨𝒥, hK, lifts⟩ := blo_104 (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [specialize_at_vanishing_parameter]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (specialization_le_lower_endpoint h0 eta_pos eta_lt_quarter hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @tendsto_centered_value_log _ _ _ _ _ _ _ (𝒥 P h h') ∧ IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) (Λ J) (scale_index_1 b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := spectrum_bound_of_card_le (hK P h.1 h.2).2 eta_pos.le
            (finite_evaluation_bound_nonempty h0 h1 eta_pos eta_lt_quarter hL hs)
            (evaluation_sets_subset h0 h1 eta_pos eta_lt_quarter h_loc_8971 (by linarith [h.1])) (card_mul_weight_le_two h0 h1 eta_pos eta_lt_quarter)
            (lam := scale_index_1 b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans pow_le_majorant
          exact ⟨(@tendsto_centered_value_log _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (evaluation_card_le h0 h1 eta_pos eta_lt_quarter).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [scale_lift_block_sum_laws.weight_pairing_of_twisted_conjugacy, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, h_mem_2364, hz, ?_, ?_⟩
  · exact tendsto_div_scale_index_pow hb 2 (f := fun J => exists_integral_lift_of_integer J (Λ J))
      (fil_101.mono fun J ht => weighted_sum_error_le h0 h1 (weight_pairing_bounds ht).1 (weight_pairing_bounds ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using tendsto_div_scale_index_pow hb 1 (f := fun J => frequency_weight_1 J (Λ J))
      (fil_101.mono fun J ht => by
        simpa only [pow_one] using abs_weighted_sum_error_le h0 h1 (weight_pairing_bounds ht).1 (weight_pairing_bounds ht).2
          (pow_pos (by linarith) b))

end Ari_102.Pri_101.PrimeResidues_6
