import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum)

private theorem total_order_le_sum {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) :
    total_order top o ≤ ∑ α, o α := by
  classical
  unfold total_order
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α :=
        (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section Units
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem hundred_le_u_of_scale_separation (hN : L.ScaleSeparationBounds) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.hundred_le_u_of_scale_separation.1

private theorem eventually_one_le_scale_1 (hN : L.ScaleSeparationBounds) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [hundred_le_u_of_scale_separation hN])).trans hN.lam.1

private theorem finite_scale_measure_estimate (hN : L.ScaleSeparationBounds) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := hundred_le_u_of_scale_separation hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (eventually_one_le_scale_1 hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

private theorem scale_power_mul_le_theta (hN : L.ScaleSeparationBounds) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.ThetaAdditionLaw := by
  exact_mod_cast hN.low.1

private theorem theta_addition_mul_eta_le (hN : L.ScaleSeparationBounds) : 8 * (L.S.ThetaAdditionLaw : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.inv_sq_pos
  have h₀ : 0 ≤ 8 * (L.S.ThetaAdditionLaw : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold SubobjectIntervalQuotient.trdeg_of_independent_coordinate_polynomials at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.ThetaAdditionLaw : ℝ) * L.S.η)]

private theorem scale_power_mul_succ_le (hN : L.ScaleSeparationBounds) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [hundred_le_u_of_scale_separation hN]) 36)) hN.size.1

private theorem eventually_one_le_scale (hN : L.ScaleSeparationBounds) : 1 ≤ L.J := by
  have hu := hundred_le_u_of_scale_separation hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [scale_power_mul_succ_le hN]

private theorem top_nonneg_of_scale_separation (hN : L.ScaleSeparationBounds) : 0 ≤ L.top := by
  have := eventually_one_le_scale hN
  unfold ArithmeticScaleData.top
  positivity

end Units

section Bounds
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem sqrt_error_sum_le (hN : L.ScaleSeparationBounds) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := hundred_le_u_of_scale_separation hN
  have hl := eventually_one_le_scale_1 hN
  have hη := L.S.inv_sq_pos
  have hrm := theta_addition_mul_eta_le hN
  have hρ := scale_power_mul_le_theta hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ThetaAdditionLaw :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold ArithmeticScaleData.ε
    field_simp
  rw [e₄]
  linarith

private theorem sum_log_bounds_le (hN : L.ScaleSeparationBounds) :
    prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := hundred_le_u_of_scale_separation hN
  have hl := eventually_one_le_scale_1 hN
  have hρ := scale_power_mul_le_theta hN
  have hc := L.S.exists_bihomogeneous_coordinates.nonneg
  have exists_homogeneous_specialization := hN.height_margin_inequality
  unfold prime_counting_scale ArithmeticScaleData.h
  push_cast
  set u : ℝ := (L.U : ℝ) with h_arg_6372
  set ρ : ℝ := (L.ρ : ℝ) with h_arg_4263
  set lam : ℝ := (L.S.lam : ℝ) with h_arg_14554
  set R : ℝ := (L.S.ThetaAdditionLaw : ℝ) with h_arg_11316
  have h_mem_1062 : 0 < u := by linarith
  have exh_100 : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) :=
    Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤
      2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := exists_homogeneous_specialization
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 :=
      le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := eventually_one_le_scale hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith

private theorem scale_estimate_of_admissible (hN : L.ScaleSeparationBounds) :
    (L.U : ℝ) ^ 13 * L.top + prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := hundred_le_u_of_scale_separation hN
  have hl := eventually_one_le_scale_1 hN
  have blo_104 := eventually_one_le_scale hN
  have hm := sum_log_bounds_le hN
  unfold ArithmeticScaleData.h at hm
  unfold ArithmeticScaleData.top
  set u : ℝ := (L.U : ℝ) with h_arg_6372
  set lam : ℝ := (L.S.lam : ℝ) with h_arg_14554
  have h_mem_1062 : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤
      u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg h_mem_1062.le 14) hp]
  linarith

private theorem prime_counting_scale_bound (hN : L.ScaleSeparationBounds) {s : A.Pol_101} (hs : lie_hom_of_commutator s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * lie_hom_of_commutator s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * number_field_prime_constant A.F +
        prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := hundred_le_u_of_scale_separation hN
  have hl := eventually_one_le_scale_1 hN
  have blo_104 := eventually_one_le_scale hN
  have hρ := finite_scale_measure_estimate hN
  have hfl := hN.size.2.1
  have hm := scale_estimate_of_admissible hN
  unfold ArithmeticScaleData.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with h_arg_6372
  set ρ : ℝ := (L.ρ : ℝ) with h_arg_4263
  set lam : ℝ := (L.S.lam : ℝ) with h_arg_14554
  have h_mem_1062 : 0 < u := by linarith
  have h_le_1312 : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * lie_hom_of_commutator s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * lie_hom_of_commutator s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * number_field_prime_constant A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * number_field_prime_constant A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith

private theorem prime_measure_finite_set_bound (hN : L.ScaleSeparationBounds) {s : A.Pol_101} (hs : lie_hom_of_commutator s ≤ 2 * L.J) :
    lie_hom_of_commutator s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := hundred_le_u_of_scale_separation hN
  have blo_104 := scale_power_mul_succ_le hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith

private theorem scale_error_le_half (hN : L.ScaleSeparationBounds) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := hundred_le_u_of_scale_separation hN
  have hρ := scale_power_mul_le_theta hN
  have blo_104 := eventually_one_le_scale hN
  have hη := L.S.inv_sq_pos
  have htop := top_nonneg_of_scale_separation hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.prime_density_constant
  set u : ℝ := (L.U : ℝ) with h_arg_6372
  set ρ : ℝ := (L.ρ : ℝ) with h_arg_4263
  have h_mem_1062 : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.ThetaAdditionLaw) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.ThetaAdditionLaw := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.ThetaAdditionLaw := by gcongr
      have h₄ : u ^ 12 * (L.S.ThetaAdditionLaw : ℝ) ≤ u ^ 14 * L.S.ThetaAdditionLaw := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.ThetaAdditionLaw : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.ThetaAdditionLaw) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.ThetaAdditionLaw * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith

end Bounds

theorem number_field_core_bound : lattice_parameter_condition := by
  intro arithmetic_bound_condition_2 nonnegative_bound finite_support_criterion A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum mat_106 hy
    h_loc_21951
  have hM := arithmetic_bound_condition_2 L.S
  have hU₀ : 0 < L.U := by have := hN.hundred_le_u_of_scale_separation.1; omega
  obtain ⟨-, -, -, -, h_loc_20111⟩ := finite_support_criterion L.S o hle
  obtain ⟨hint, h_loc_18941⟩ := h_loc_20111 top bot mat_106
  have ind_103 : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.FixedPairDecomposition (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) :=
    L.S.exists_bihomogeneous_coordinates.has_100.exists_of_small_exception (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      ind_103 (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.aeval_preserves_congruence (g v), RealScaleEstimates.bounded_filtration_permute hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have h_loc_14037 : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.Pol_101) := fun v => hsN v v.2
  have h_loc_22266 : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have h_loc_17076 : ∀ v, A.D (g v • y) = A.D y := fun v => A.degree_invariant_of_weight_parity (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => h_loc_17076 v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + prime_counting_scale L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
    have := scale_estimate_of_admissible hN
    linarith
  have hT : lie_hom_of_commutator s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact prime_measure_finite_set_bound hN hs
  have hμ : (total_order top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (total_order top o : ℝ) ≤ L.U := by
      exact_mod_cast (total_order_le_sum (mat_106.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.parameter_nonneg_4 (Nat.cast_nonneg _)
  have hlo_133 := nonnegative_bound L.S Z w (relation_of_nonmembership o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (total_order top o * L.S.κ) mat_106.1 hint h_loc_18941.le h_loc_14037
    hN.low.2.2.2 hX hT h_loc_21951
  have hH := L.S.exists_bihomogeneous_coordinates.has_100.height C s h_loc_14037
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := prime_counting_scale_bound hN hs
    push_cast at this ⊢
    linarith
  · have hlo_101 : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) +
        √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (total_order top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := sqrt_error_sum_le hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
        2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := scale_error_le_half hN
      push_cast
      linarith
    exact hM.mono hlo_133 hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hlo_101⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
