import P.UniformLocalApproximationCondition_M62012

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

theorem homogeneous_elimination_estimate_1 (P : HomogeneousEliminationData) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntegrableFunctions_4.vanishing_of_torsion_vanishing j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (Ari_100 B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (height_bound_scaled_monomial : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(admissible_polynomial_family_estimate j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have h_ne_140 : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_ne_140
  have h_loc_17422 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntegrableFunctions_4.measure_error_le j hκ hS hfin fun ω hω => IntegrableFunctions_4.arithmetic_family_local_bound j hκ hε hε' hA hAN hN (height_bound_scaled_monomial ω hω)
  rw [h_loc_17422] at h
  simpa only [hr, mul_assoc] using h

theorem pairing_scale_cancel {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntegrableFunctions_4.vanishing_of_torsion_vanishing, IntegrableFunctions_4.scale_variance_eq_div_sq _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring

theorem pairing_error_bound_spec (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ pairing_error_bound b n ε ∧ 20 * (n : ℝ) ≤ pairing_error_bound b n ε ∧
      Real.exp (-(pairing_error_bound b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have form_nonneg_of_mem : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_loc_12444 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_loc_24386 : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : pairing_error_bound b n ε = 4 * n * M := rfl
  have hq : pairing_error_bound b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have h_loc_17350 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have analytic_differentiability_14 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt h_loc_24386
      nlinarith [Real.sqrt_nonneg X]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have com_102 : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := com_102

theorem constant_family_lower_bound {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0) := by
  unfold IntegrableFunctions_4.vanishing_of_torsion_vanishing
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntegrableFunctions_4.gaussian_density_formula _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have h_loc_24529 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

theorem pairing_tail_estimate {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (h_loc_18716 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (h_le_4946 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : HomogeneousEliminationData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.AffineRelationSystem j (σ ^ 2) ∧
      (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (bounded_real_vectors B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have h_lt_557 : 0 < ν := by positivity
  have h_le_6752 : ν ≤ ε := div_le_self hε.le hA₁
  have h_loc_1235 : A * ν = ε := by rw [hν]; field_simp
  set c := (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntegrableFunctions_4.kernel_value_pos _ one_pos _) (by positivity)
  intro σ h_ne_zero_819
  have h_le_3774 : 3 ≤ σ := (le_max_left _ _).trans h_ne_zero_819
  have hσ : 0 < σ := by linarith
  have h_loc_15676 : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h_ne_zero_819)
  let P : HomogeneousEliminationData :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntegrableFunctions_4.vanishing_of_torsion_vanishing j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using pairing_scale_cancel j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos h_lt_557 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have h_mem_1866 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have exists_chain_preimage := @homogeneous_elimination_estimate_1 P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← h_loc_1235]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, epsilon_le_one_div_hundred := hε', discriminant_eq := rfl, cartan_matrix_a_pos_def := mul_pos hA hσ
        exi_138 := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        five_mul_le_radius := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        measurable_box_condition := fun G hG hG' => exists_chain_preimage hG' (P.measurable_set_arithmetic_family_1 hG) (P.volume_arithmetic_family hΔ.le hG) ?_
        measurable_box_condition_1 := fun G hG hG' => exists_chain_preimage hG' (P.measurable_set_prime_transform hG) (P.volume_scaled_set hΔ.le hG) ?_
        tail := ?_
        scalar_nonneg := show 0 ≤ A * σ / (2 * n) by positivity
        field_tower_derivation_property_of_uniformity := fun β => ?_
        small := ?_ }
    · rintro ω ⟨wed_100, hx⟩ β
      have h₁ := wed_100 β
      have h₂ := hG' _ hx β
      simp only [elliptic_quotient_parameter, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨wed_100, hx⟩ β
      have h₁ := wed_100 β
      have h₂ := hG' _ hx β
      simp only [elliptic_quotient_parameter, HomogeneousEliminationData.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntegrableFunctions_4.measure_coordinate_tail_le j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (h_le_6752.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_loc_18716 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (le_volume_bounded_vectors hN) hr₀.le

theorem finite_measure_condition_holds_4 : affine_relation_system_with_error_bounds := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  have h_loc_24529 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, h_loc_18716⟩ := pairing_error_bound_spec b n hn hε hε₁
  have h_loc_23040 := constant_family_lower_bound j n (pairing_error_bound b n ε) hjn
  have hA : 0 < pairing_error_bound b n ε := by linarith
  have h_lt_557 : 0 < approximation_error b n ε := div_pos hε hA
  have h_loc_3343 : approximation_error b n ε = ε / pairing_error_bound b n ε := rfl
  set A := pairing_error_bound b n ε with h_arg_14139
  set ν := approximation_error b n ε with hν
  set c := (IntegrableFunctions_4.vanishing_of_torsion_vanishing j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have nonvanishing_on_closed_ball_of_frequently : shift_profile_2 b n ε ≤ c := mul_le_mul_of_nonneg_right h_loc_23040 (by positivity)
  have h_lt_482 : 0 < shift_profile_2 b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε h_lt_557) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => h_loc_24529 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (shift_profile_2 b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos h_lt_482 (pow_pos (mul_pos hε h_lt_557) _))
  set Y := (b * n : ℝ) / D with hY
  have h_mem_1528 : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have h_loc_19799 : error_scale b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have h_lt_505 : 0 < error_scale b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq h_loc_19799.symm)
  have h_le_5517 : Y ≤ error_scale b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ error_scale b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq h_loc_19799.symm
    have h2 := Real.sq_sqrt h_mem_1528
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / error_scale b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / error_scale b n ε ^ 2 ≤ (b * n : ℝ) / error_scale b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have h_loc_1524 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← h_loc_3343]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nonvanishing_on_closed_ball_of_frequently (by positivity)) (by positivity)
  have h_le_4946 : 5 * (ε / A) ≤ error_scale b n ε := by rw [← h_loc_3343]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq h_loc_19799.symm
  have wed_100 : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos h_lt_482 wed_100, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, abv_100⟩ := pairing_tail_estimate j hε hε' form_nonneg_of_mem h_loc_24529 hA₁ hAn h_loc_18716 h_lt_505 h_le_4946 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ abv_100⟩
  show shift_profile_2 b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← h_loc_3343]
  exact mul_le_mul_of_nonneg_right nonvanishing_on_closed_ball_of_frequently wed_100.le

end w_arith.E.ConstantFamily_1
