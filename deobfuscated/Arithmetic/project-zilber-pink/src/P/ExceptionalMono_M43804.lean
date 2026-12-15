import P.UniformArithmeticBounds_M71333

noncomputable section
namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)
open w_arith.RelativeForm_1 (EtaleSolution augmented_coordinate_pair_condition height_1)
variable {F : Type} [Field F]

namespace polynomial_evaluation_bound_3

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional_1 e t)
    (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨P, hP, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, exi_115⟩ := h
  exact ⟨P, hP, ⟨exists_weighted_homogeneous_monic_relation.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, exi_115⟩

theorem one_le_height_1 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ height_1 c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [height_1]
  linarith

theorem add_two_le_majorant_2 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem iterate_mono_of_prime_power_window {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := add_two_le_majorant_2 hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end polynomial_evaluation_bound_3

open polynomial_evaluation_bound_3 in
theorem polynomial_evaluation_bound_9 : polynomial_evaluation_bound_3 := by
  intro local_log_height init adjoin_ratios_of_span a G h_le_3110 step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    wed_100 hH h_loc_4271
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := number_field_bound M F
  have h_le_2666 : 1 ≤ η := ((local_log_height F).2 M).1
  have h_le_477 : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have h_le_6607 : 10 ≤ M := by
    have h1 := add_two_le_majorant_2 h_le_3110 g
    have h2 : G^[1] g ≤ M := iterate_mono_of_prime_power_window h_le_3110 g (by omega)
    simp only [Function.iterate_one] at h2
    have h_loc_9582 : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, h_le_2943, log_height_rat_cast_le_1⟩ := adjoin_ratios_of_span M K h_le_6607
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h_lt_849 : ∀ j ≤ K, 0 < B j := fun j hj => first_period_eq.trans (h_le_2943 j hj)
  have h_le_6524 : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have h_ne_zero_173 : 0 ≤ H := (mul_pos (h_lt_849 0 (Nat.zero_le _)) (by linarith)).le.trans h_le_6524
  have hnone : ∀ j ≤ K, ∀ (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) A, 𝓛.Pol_100 (G^[3 * j] g) →
      EtaleSolution 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      height_1 c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs h_loc_19600
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have hlo_167 : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact iterate_mono_of_prime_power_window h_le_3110 g (by omega)
      exact_mod_cast this
    have h_loc_23063 := h_lt_849 j hj
    have h2 : height_1 c₀ * B j ≤ H := (le_div_iff₀ h_loc_23063).1 h_loc_19600
    have h3 := one_le_height_1 c₀
    have h4 : (M : ℝ) * height_1 c₀ < B j * height_1 c₀ := mul_lt_mul_of_pos_right (h_le_2943 j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hlo_167 (by linarith : (0 : ℝ) ≤ height_1 c₀)]
  have h_loc_3471 : ∀ j ≤ card σ, Exceptional_1 (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Pol_100 (G^[3 * j] g) ∧ EtaleSolution 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ height_1 c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, h_loc_17569⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx wed_100
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, h_loc_17569, ?_⟩
      rw [hh, le_div_iff₀ (h_lt_849 0 (Nat.zero_le _)), mul_comm]
      exact h_le_6524
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, h_loc_17569, h_loc_19600⟩
      · exact Or.inl hE
      have h_loc_17870 : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j h_loc_17870.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have h_le_5658 : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact iterate_mono_of_prime_power_window h_le_3110 g (by omega)
      have continuous_matrix_eq : G (G^[3 * j] g) ≤ M := le_trans (by have := add_two_le_majorant_2 h_le_3110 (G (G^[3 * j] g)); omega) h_le_5658
      have lift_compatibility_1 : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact iterate_mono_of_prime_power_window h_le_3110 g (by omega)
      have h_le_3732 := one_le_height_1 c₀
      have h_loc_23063 := h_lt_849 j h_loc_17870.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height_1 c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height_1 c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (height_1 c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (height_1 c₀ + η) := mul_le_mul_of_nonneg_right (log_height_rat_cast_le_1 j h_loc_17870).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ h_loc_23063).1 h_loc_19600
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, h_loc_17569 i, (hρ i).1⟩) hy hl ha hS hA rfl h_loc_4271 (((local_log_height F).2 _).2.2 _ h_le_5658) hbase with
        hE | ⟨h_loc_4366, c', A', hS', hA', hs', h_arg_14023, h_loc_22106⟩
      · exact Or.inl (exceptional_mono_1 hE (Nat.pow_le_pow_right (by norm_num) continuous_matrix_eq))
      refine Or.inr ⟨h_loc_4366, c', A', ?_, hA', by omega, fun i => h_arg_14023 i _ (h_loc_17569 i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast lift_compatibility_1
      have h_loc_15793 : (2 : ℝ) ^ G (G^[3 * j] g) * (height_1 c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two continuous_matrix_eq) h_loc_19600 (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (height_1 c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg h_loc_15793 (div_nonneg h_ne_zero_173 hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have h_le_6525 : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (height_1 c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg h_ne_zero_173 hQ.le)
      calc height_1 c' + η ≤ height_1 c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (height_1 c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add h_loc_19600 (mul_le_mul hN hmax h_le_6525 first_period_eq.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (log_height_rat_cast_le_1 j h_loc_17870).2 h_ne_zero_173
        _ = H / B (j + 1) := by ring
  rcases h_loc_3471 (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, h_loc_19600⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end w_arith.FieldPointFunctor
