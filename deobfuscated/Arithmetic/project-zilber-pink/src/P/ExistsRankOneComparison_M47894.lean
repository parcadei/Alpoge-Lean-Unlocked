module
public import P.RankOneModulusNeZero_M25680
public import P.FiltrationPolynomialData_M06080
public import P.GaloisTowerOfConstantPeriod_M58017
public import P.NonnegOfInvariantApproximation_M68529

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace PlaceIntegration_2

namespace FiniteFieldFamilies_1

theorem exists_rank_one_comparison (hH : galois_field_measure_condition L) (hR : galois_number_field_condition_4 L) :
    ∃ cF : ℕ, ∀ {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
      [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : RationalUltrascale, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.ultrascale.T → w.ball_scale_condition cF s D.g →
    ∀ (J : ∀ α, w.scaled_measure_family s (D.M α) (fun τ' => (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals)) (α : κ) (Y : characteristic_locus → mem_of_coordinate_extension w.D (D.M α)), siegel_uniformization_1 Y →
      matrix_family_bilinear_form (w.coordinate_measure (J α) Y) (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) D.N₀ (w.conjugate_integer_family 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := com_125.Field.Quantitative_1.filtration_polynomial_data hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ add_le_pow_add_succ _ representation_mem_of_pair _ D hcF hk hc s hsn hsY h_loc_23778 h_loc_2028 J α Y h_mem_1021
  have pol_110 : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.hundred_le_thirtieth_power
  have h_loc_7426 : s.T = D.sc.T ^ k := h_loc_23778.trans D.local_valuation_condition_30.2.2.2.2.1
  have h_le_3913 : D.sc.T ≤ s.T := by rw [h_loc_7426]; exact le_self_pow₀ pol_110 (by omega)
  have h_cont_126 : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, h_loc_22088, _⟩, _⟩ := D.log_terms_le_fractional_powers
  have h_le_1699 : 1 ≤ D.g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_mem_2083 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.prime_power_scale_le α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ pol_110)
      (Real.one_le_rpow tangent_size_one_of_height_axioms (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨h_loc_11844, exists_strip_exp_power, backward_orbit_weight_2⟩ := D.tiles α
  obtain ⟨C, hC⟩ := galois_tower_of_constant_period (D.exists_common_period_mod_ideal α) D.σ (n := s.n) D.filtration_mono h_loc_11844 exists_strip_exp_power backward_orbit_weight_2 (D.eq_one_on_interval α) (D.eq_zero_of_cutoff_le α)
    (by rw [hsn]; exact D.period_index_le α) s.one_le_parameter
  have theta_pos_1 : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.underlying_prime_eq]
    refine D.exp_eta_le_discounted_base.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le adj_101 h_le_3913
    linarith
  have hst : ∀ τ', (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals =
      (C.S ((D.exists_common_period_mod_ideal α).n + 1) τ').concatenate_intervals := by
    intro τ'
    funext m μ
    unfold ValuativeRankOneBounds.concatenate_intervals
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.residue_field_map_factorization_1]
    rfl
  have : NeZero (D.N₀ * D.u α) := inst_ne_zero_modulus D α
  let J' : w.scaled_measure_family s (D.N₀ * D.u α) (fun τ' => ((C.mono theta_pos_1).S ((D.exists_common_period_mod_ideal α).n + 1) τ').concatenate_intervals) :=
    fun τ' => Classical.choose (com_125.Field.Quantitative_1.FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (com_125.Field.Quantitative_1.FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr w (J α τ') (hst τ'))
  have h_loc_16168 : w.coordinate_measure J' Y = w.coordinate_measure (J α) Y := by
    unfold FlatUltrafilterModel.coordinate_measure
    simp only [hJ']
  rw [← h_loc_16168]
  refine hcf w s D.g h_loc_2028 D.p₀ ?_ ?_ ((D.exists_common_period_mod_ideal α).n + 1) 1 D.σ ?_ (C.mono theta_pos_1) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y h_mem_1021
  · rw [D.underlying_prime_eq]; exact D.ideal_factor_eq_one
  · rw [D.underlying_prime_eq]; exact D.modulus_le_two_mul_pow.trans h_le_3913
  · have := D.period_index_le α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.underlying_prime_eq]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.prime_power_window_spec Q hQ).2.1 (Subtype.ext h)
  · rw [D.underlying_prime_eq]
    refine le_trans ?_ (D.prime_power_scale_le α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [h_loc_7426, ← pow_mul]
    exact pow_le_pow_right₀ pol_110 h_cont_126
  · rw [hsY, hsn, h_loc_7426]
    have h0 := D.scale_le_prod
    have exists_square_parameter_configuration : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.beta_condition.le (pow_nonneg adj_101.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (pow_nonneg adj_101.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ h_mem_2083 (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h_cont_126)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.beta_condition.le (pow_nonneg adj_101.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left exists_square_parameter_configuration hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (rank_one_modulus_ne_zero D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (ne_zero_base_modulus_1 D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (ne_zero_coordinate_modulus D α).out
    have e : representation_mem_of_pair = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.eq_mul_factor α).trans (congrArg (· * D.v' α) (D.factor_eq_prime_prod α))
    have hle : D.N₀ * D.u α ≤ representation_mem_of_pair := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have exh_100 : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (representation_mem_of_pair : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (representation_mem_of_pair : ℝ) := mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)
      _ ≤ D.z := D.card_mul_log_le
      _ ≤ D.sc.T := D.valuation_bound_of_transcendental_ratio
      _ ≤ s.T := h_le_3913


theorem uniform_coordinate_restriction (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair)
    (hX : siegel_uniformization_1 (fun o i => X i o)) (i : κ × Fin D.N) : siegel_uniformization_1 (coordinate_restriction D X i) := by
  haveI := rank_one_modulus_ne_zero D
  have hA : ∀ j : κ × Fin D.N, add_le_pow_add_succ j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.factor_eq_prime_prod j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, representation_mem_of_pair = add_le_pow_add_succ j.1 * D.v' j.1 := fun j => D.eq_mul_factor j.1
  have ht := com_125.Field.joint_uniformization_witt_coordinates (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (add_le_pow_add_succ := fun j : κ × Fin D.N => add_le_pow_add_succ j.1) hA hq hX
  have hi := (joint_iff_marginals_and_independence.1 ht).1 i
  exact (uniform_pair_iff (E := coordinate_restriction D X i)
    (E' := fun o => split_witt_coordinates w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end FiniteFieldFamilies_1

theorem exists_row_state_parameter (hH : galois_field_measure_condition L) (hR : galois_number_field_condition_4 L) :
    ∃ cF : ℕ, ∀ {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ}
      [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair] (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : RationalUltrascale, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.ultrascale.T → w.ball_scale_condition cF s D.g →
    ∀ (J : ∀ α, w.scaled_measure_family s (D.M α) (fun τ' => (conjugate_bound_family D.σ (D.g.rank_one_bounds_of_indices (D.iA α) (D.is_term_binary_apply α)) ((D.exists_common_period_mod_ideal α).rank_one_bounds_1 (D.iA α)) τ').concatenate_intervals)) (X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair), siegel_uniformization_1 (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      matrix_family_bilinear_form (w.coordinate_measure (J i.1) (coordinate_restriction D X i)) (witt_lift_matrix_condition w.W fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) D.N₀ (w.conjugate_integer_family 1 (coordinate_restriction D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := FiniteFieldFamilies_1.exists_rank_one_comparison hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ add_le_pow_add_succ _ representation_mem_of_pair _ D hcF hk hc s hsn hsY h_loc_23778 h_loc_2028 J X hX i
  exact hcf D hcF hk hc s hsn hsY h_loc_23778 h_loc_2028 J i.1 (coordinate_restriction D X i) (FiniteFieldFamilies_1.uniform_coordinate_restriction D X hX i)

end PlaceIntegration_2
end com_125.Field.Quantitative_1
