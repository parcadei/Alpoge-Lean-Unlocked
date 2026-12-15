import P.BaseOfValuationConditions_M50873

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.SchemeSetting_1
open w_arith.AbelianHeights_1 Matrix Complex MvPolynomial

theorem matrix_bound_of_positive_level (g M : ℕ) (hM : 0 < M) : level_relation_vanishing_under_aut g M hM := by
  obtain ⟨hdesc, h_arg_6268⟩ := uniform_matrix_bound_of_local_bounds polynomial_elimination_criterion_2
    polynomial_relation_lemma polynomial_relation_condition_holds_7 polynomial_level_condition_holds
    uniform_level_condition_holds level_polynomial_bound
    (fun g M => bounded_polynomial_condition_holds (g := g) (M := M)) level_polynomial_condition_holds
    finite_fourier_identity (fun g M => polynomial_level_condition_holds_1 (g := g) (M := M))
    polynomial_family_hypothesis_holds matrix_bound_of_level_pos level_polynomial_criterion
  exact polynomial_system_lemma complex_polynomial_criterion g M hM (hdesc g M) (h_arg_6268 g M hM)

theorem exists_admissible_representative_mod {L : ℕ} (hL : 0 < L) (y : ℤ) : ∃ (a : Fin L) (p : ℤ), y = (a : ℕ) + L * p := by
  have hz : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_lt_of_pos y hz
  have h2 := Int.emod_nonneg y hz.ne'
  refine ⟨⟨(y % L).toNat, by omega⟩, y / L, ?_⟩
  show y = ((y % L).toNat : ℤ) + _
  rw [Int.toNat_of_nonneg h2, Int.emod_add_mul_ediv]

theorem finite_matrix_family_property_1 : cyclotomic_action_on_cone_values := by
  intro g
  obtain ⟨M₂, p₂, h₂⟩ := polynomial_chart_theorem g
  refine ⟨4 * M₂, by positivity, fun L hL hd σ k hk τ hτ => ?_⟩
  have analytic_complexity_bound : 4 ∣ L := dvd_trans ⟨M₂, rfl⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, prime_bound_of_valuation_reduction⟩ := exists_admissible_representative_mod (L := 2 * L ^ 2) (by positivity) k
  have h_loc_17226 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast prime_bound_of_valuation_reduction
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, ex_zpow, map_zpow₀, hk, ← ex_zpow, mul_div_assoc]
  have h_loc_9611 : σ (complex_level_coefficient L 1) = complex_level_coefficient L k' := by
    have e1 : complex_level_coefficient L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [complex_level_coefficient, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, complex_level_coefficient, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_loc_17226]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (complex_level_coefficient L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [complex_level_coefficient] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : complex_level_coefficient L k' = complex_level_coefficient L 1 ^ k' := by
      rw [complex_level_coefficient, complex_level_coefficient, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_loc_9611, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := number_field_polynomial_bound_holds_5 g L hL k' hcop
  have hε : ∀ c : Der_100 g L, rank_condition_coefficient L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := polynomial_degree_condition_holds_4 g L hL analytic_complexity_bound τ hτ
  have hχ' : ∀ c ∈ T, theta_value_at_level L τ c ≠ 0 := by
    rw [rank_condition_polynomial_1, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [period_coordinate_value] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := h₂ L hL (dvd_trans ⟨4, by ring⟩ hd)
    (fun c => σ (theta_value_at_level L τ (w.symm c)) / rank_condition_coefficient L k' (w.symm c))
    (fun P hP => by
      have := matrix_bound_of_positive_level g L hL σ k' hcop h_loc_9611 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, theta_polynomial_condition_holds g L hL k' analytic_complexity_bound hcop w hw T hT, by
      rw [rank_condition_polynomial_1, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (theta_value_at_level L τ c) = rank_condition_coefficient L k' c * (s * theta_value_at_level L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, period_coordinate_value] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => exists_admissible_representative_mod hL (-y (.inr j))
    choose b q hq using fun j => exists_admissible_representative_mod hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_loc_17177 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : upper_half_plane_relation g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [theta_translate_eq_exp_mul τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      theta_translate_eq_exp_mul τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_loc_17177]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_loc_17226),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [rank_condition_coefficient, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_loc_17177, yr, hw, shift_derivation_index]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end SiegelGeometry.SchemeSetting_1
