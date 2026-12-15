import P.AbsPowerBound_M23956
import P.SmallErrorProductBound_M79145
import P.ExistsDiscriminantLogBound_M87647

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def prime_set_condition_2 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ),
  𝒥.normalized_moment_condition_1 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) → 2 * k + 8 ≤ p →
  independent_sum_pair_condition (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) α γ a k
    (η * (n * ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def prime_finset_bound_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n),
  (∀ P ∈ prime_window_1 W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    independent_sum_pair_condition (W.exists_nonsingular_derivative_matrix P) (exists_integral_lift_of_integer W.scale W.prime_window_values) α γ a k (W.prime_sum_term k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.prime_sum_term k s ∧
      W.prime_sum_term k s ≤ n * ((scale_index_1 W.index_2 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.prime_family_weight_1 ^ 2)

def prime_parameter_condition : Prop := prime_set_condition_2 → prime_finset_bound_condition

theorem prime_finset_bound_holds : prime_set_condition_2 := by
  intro n σ _ _ α γ eva_108 a ha k p _ _ W η Λ 𝒥 l hK hη complex_coordinates hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, h_loc_18941, parts⟩ := ResidueIntegration_1.exists_equalized_weight_vectors eva_108 ha
  have dep : ∀ (l : Λ) m, norm_kronecker_eq_mul (fun j => ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a (α, l, j)) (m + 1) ≤
      norm_kronecker_eq_mul (fun j => ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a (γ, l, j)) m := fun l m => by
    rw [ResidueIntegration_1.kronecker_norm_low_eq_mul, ResidueIntegration_1.kronecker_norm_low_eq_mul]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tendsto_centered_value_log 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (ResidueIntegration_1.exists_branched_fibers_and_pullback E α γ (reduce_mod_prime (N v))) (ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := ResidueIntegration_1.exists_residue_digit_decomposition_1 (N v)
    simpa only [one_mul, ResidueIntegration_1.exp_indicator_eq_sub_shift] using ResidueIntegration_1.combination_update_unit hE eva_108 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := ResidueIntegration_1.exists_common_number_field hs
  simp only [label]
  rw [ResidueIntegration_1.exp_indicator_eq_sub_shift, ResidueIntegration_1.exp_indicator_eq_sub_shift, ResidueIntegration_1.combination_update_unit hE eva_108 𝒥 hβ hχ dep,
    ResidueIntegration_1.square_comb_eq_gram 𝒥 hE, h_loc_18941,
    ResidueIntegration_1.second_coordinate_reindex hN fun t => 𝒥.comb (ResidueIntegration_1.exists_branched_fibers_and_pullback E α γ t) (ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := ResidueIntegration_1.moment_bound_of_distinct 𝒥 hE eva_108 hK hη complex_coordinates hl (b := ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ b)
    (fun l m => by simp only [ResidueIntegration_1.field_tower_derivation_property_of_uniformity, ResidueIntegration_1.kronecker_norm_low_eq_mul, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (ResidueIntegration_1.coordinate_cost_le_sum (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      ResidueIntegration_1.weighted_transfer_sum_bound 𝒥 (ResidueIntegration_1.uniformization_projective_transform hE eva_108 t) hη complex_coordinates hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ResidueIntegration_1.exists_discriminant_log_bound (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ResidueIntegration_1.card_mul_bound_nonneg hη complex_coordinates hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem prime_window_bounds_2 {J : ℝ} {P : Nat.Primes} (hP : P ∈ prime_window_1 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold prime_window_1 at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem real_parameter_estimate_1 {n k t J lam exists_integral_lift_of_integer m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (h_le_4696 : 0 ≤ exists_integral_lift_of_integer) (h_arg_3965 : exists_integral_lift_of_integer ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have blo_104 : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem prime_set_comparison : prime_parameter_condition := by
  intro h_le_3236 A d n W
  have hT := W.residue_weight_bounds_2
  have hη := weight_pairing_bounds hT.fil_101
  obtain ⟨𝒥, h_arg_1708, -⟩ := hT.exists_nonsingular_derivative_matrix
  have hl : ∀ x ∈ W.prime_window_values, 0 < x ∧
      PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy W.scale) x ≤ ((scale_index_1 W.index_2 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans pow_le_majorant⟩
  refine ⟨fun P hP σ _ _ α γ a k eva_108 ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := prime_window_bounds_2 hP
    obtain ⟨hK, hζ⟩ := h_arg_1708 P h₁ h₂
    have key := h_le_3236 eva_108 a ha k P (A.res P) (weight_pairing_of_twisted_conjugacy W.scale) W.prime_window_values (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold SubspaceScaleData.prime_sum_term
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.prime_family_weight_1 := W.fil_101.parameter_bounds_1.2.1
    have htJ : W.prime_family_weight_1 ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.fil_101.scale_pow_le_3
    obtain ⟨hκ, h_loc_10439, -, hX⟩ := natural_number_bound_holds W
    exact real_parameter_estimate_1 (t := W.prime_family_weight_1) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (h_loc_10439.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end ExplicitBounds_1
