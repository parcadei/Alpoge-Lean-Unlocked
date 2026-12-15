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

theorem abs_entry_list_prod_le : det_scaled_evaluations_eq_smul η ≤ η := by linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η), ResidueIntegration_1.exp_step_le_one_add hη complex_coordinates]

theorem lower_scale_gap_bound (hx : 0 < x) : lo η x * det_scaled_evaluations_eq_smul η ≤ specialize_at_vanishing_parameter η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (ResidueIntegration_1.lo_pos_and_le complex_coordinates hx).le).trans_eq ?_
  rw [lo, specialize_at_vanishing_parameter, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem exp_factor_le_scale_sq (hx : 0 < x) : specialize_at_vanishing_parameter η x ≤ (1 + η) * lo η x := by
  rw [lo, specialize_at_vanishing_parameter, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem weighted_sum_two_sided_bound (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * det_scaled_evaluations_eq_smul η ≤ finite_set_scale η Λ ∧ finite_set_scale η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * det_scaled_evaluations_eq_smul η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lower_scale_gap_bound hη complex_coordinates (hΛ l hl),
    Finset.sum_le_sum fun l hl => (ResidueIntegration_1.interval_width_le hη complex_coordinates (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem finite_spectrum_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * det_scaled_evaluations_eq_smul η ≤ finite_spectrum_bound η Λ ∧ finite_spectrum_bound η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * det_scaled_evaluations_eq_smul η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := ResidueIntegration_1.lo_pos_and_le complex_coordinates (hΛ l hl)
    have le := ResidueIntegration_1.lo_le_specialization hη (hΛ l hl)
    rw [show (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) / 2 = (specialize_at_vanishing_parameter η l + lo η l) / 2 * (specialize_at_vanishing_parameter η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (lower_scale_gap_bound hη complex_coordinates (hΛ l hl)) (mul_nonneg pos.le (ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [exp_factor_le_scale_sq hη complex_coordinates (hΛ l hl)])
      (ResidueIntegration_1.interval_width_le hη complex_coordinates (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendsto_ratio_of_twisted_power {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + weight_pairing_of_twisted_conjugacy J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((weight_pairing_tendsto_zero.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J blo_104 => ?_) (h.mono fun J blo_104 => ?_)
  · exact div_le_div_of_nonneg_right blo_104.1 (hl J)
  · exact (div_le_div_of_nonneg_right blo_104.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (complex_coordinates : η < 1 / 4)
include h0 h1 hη complex_coordinates

theorem finite_evaluation_bound_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (finite_evaluation_bound θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := abs_weighted_sum_error_le h0 h1 hη complex_coordinates hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem evaluation_sets_subset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ finite_evaluation_bound θ η L, exists_group_factorization η l ⊆ ima_100 p := by
  intro l hl
  obtain ⟨low, high⟩ := evaluation_index_bounds h0 h1 hη complex_coordinates (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem card_mul_weight_le_two : (finite_evaluation_bound θ η L).card * det_scaled_evaluations_eq_smul η ≤ 2 :=
  (mul_le_mul (evaluation_card_le h0 h1 hη complex_coordinates) (abs_entry_list_prod_le hη complex_coordinates) (ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure IndependentSumNormalForm {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : IndependentSum W n) : Prop where
  moment_bounds_of_normalization : IndependentSumAdditivity ζ' (finite_spectrum_bound η Λ) (finite_set_scale η Λ) lam
  exact : BlockNormalForm ζ' (finite_spectrum_bound η Λ)
  mab_100 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem IndependentSumNormalForm.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ coordinate_values ξ : IndependentSum W n} (h : IndependentSumNormalForm η Λ lam ζ' ζ) (e' : @coordinate_values = @ζ') (e : @ξ = @ζ) : IndependentSumNormalForm η Λ lam coordinate_values ξ := by
  subst e' e
  exact h

theorem spectrum_bound_of_card_le {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : NormalizedMomentBounds W n η Λ} (h : moment_admissibility 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, exists_group_factorization η l ⊆ ima_100 p)
    (card : Λ.card * det_scaled_evaluations_eq_smul η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, specialize_at_vanishing_parameter η l ≤ lam) : ∃ ζ', IndependentSumNormalForm η Λ lam ζ' (tendsto_centered_value_log 𝒥) := by
  obtain ⟨ζ', moment_bounds_of_normalization, exact, mab_100⟩ := h ne sub lam hl
  refine ⟨ζ', moment_bounds_of_normalization, exact, fun E a hE => le_of_sq_le_sq ((mab_100 E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem moment_admissibility_bound {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (hB : normalized_moment_condition d fun p _ _ _ 𝒥 => moment_admissibility (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) (Λ J) (scale_index_1 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => frequency_weight_1 J (Λ J) / scale_index_1 b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => finite_evaluation_bound θ (weight_pairing_of_twisted_conjugacy J) (Real.log J ^ b)
  have fil_101 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * weight_pairing_of_twisted_conjugacy J < 1 - θ :=
    (weight_pairing_tendsto_zero.const_mul 3).eventually_lt_const (by linarith)
  have residue_weight_bounds_2 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n, PrimeSumParameters_1 d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) (Λ J) (scale_index_1 b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, fil_101, small, eventually_log_pow_le_rpow_1 b one_pos, eventually_ge_atTop 2]
      with J exists_nonsingular_derivative_matrix ht small range blo_104
    obtain ⟨hη, complex_coordinates⟩ := weight_pairing_bounds ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := evaluation_index_bounds h0 h1 hη complex_coordinates hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := exists_nonsingular_derivative_matrix (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (specialization_le_lower_endpoint h0 hη complex_coordinates hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' extend_valuation_transfer using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      spectrum_bound_of_card_le (hKN P h.1 h.2).2 hη.le (finite_evaluation_bound_nonempty h0 h1 hη complex_coordinates hL small)
        (evaluation_sets_subset h0 h1 hη complex_coordinates low (high.trans h.1)) (card_mul_weight_le_two h0 h1 hη complex_coordinates) (lam := scale_index_1 b J)
        fun l hl => (mem l hl).2.trans pow_le_majorant
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendsto_centered_value_log (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (evaluation_card_le h0 h1 hη complex_coordinates).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [weight_pairing_of_twisted_conjugacy, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (extend_valuation_transfer P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := residue_weight_bounds_2.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_div_scale_index_pow (by omega) 2 (fil_101.mono fun J ht => ?_), ?_⟩
  · exact weighted_sum_error_le h0 h1 (weight_pairing_bounds ht).1 (weight_pairing_bounds ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_div_scale_index_pow (b := b) (by omega) 1 (f := fun J => frequency_weight_1 J (Λ J))
      (fil_101.mono fun J ht => by
        simpa only [pow_one] using abs_weighted_sum_error_le h0 h1 (weight_pairing_bounds ht).1 (weight_pairing_bounds ht).2 (by positivity))

end Ari_102.Pri_101.PrimeResidues_6
