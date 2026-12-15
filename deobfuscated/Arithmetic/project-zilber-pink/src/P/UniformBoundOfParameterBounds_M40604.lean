module
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.LogarithmicComparison

theorem uni_113 {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem log_covering_bound {T β N R G' RationalSymplecticTransport AnalyticParametrization B₁ B₂ extension_set_of_finset : ℝ} {c c₁ tot_100 k : ℕ}
    (hT : 2 ≤ T) (extension_size_le : 1 ≤ extension_set_of_finset) (h_lt_1085 : extension_set_of_finset ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (h_arg_7552 : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (h_le_6531 : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (h_loc_19548 : tot_100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (h_le_7589 : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (h_le_1733 : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (h_le_7768 : 1 ≤ RationalSymplecticTransport) (hRs : RationalSymplecticTransport ≤ (N * R * T ^ 20) ^ tot_100 + (T ^ k) ^ (c₁ + 110)) (h_le_4388 : 0 ≤ AnalyticParametrization)
    (hBs : AnalyticParametrization ≤ N * G' + (N * R * T ^ 20) ^ tot_100 + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ tot_100 + 2 * B₁ + B₂ +
        100 * extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / ((T ^ k) ^ 20)⁻¹) +
        100 * extension_set_of_finset ^ 3 * (22 * RationalSymplecticTransport + 56) * Real.log (100 * extension_set_of_finset * (22 * RationalSymplecticTransport + 56) *
          (2 * AnalyticParametrization + 2 * B₁ + 100 * extension_set_of_finset * RationalSymplecticTransport * Real.log (100 * RationalSymplecticTransport / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have adj_101 : (0:ℝ) ≤ T := by linarith
  have h_le_1699 : (1:ℝ) ≤ β := le_trans (one_le_pow₀ pol_110) hβ
  have h_ne_zero_1056 : (0:ℝ) ≤ β := by linarith
  have hlo_118 : (0:ℝ) ≤ R := by linarith
  have lie_103 : (0:ℝ) ≤ N := by linarith
  have h_loc_15926 : (0:ℝ) ≤ extension_set_of_finset := by linarith
  have h_lt_515 : (0:ℝ) ≤ RationalSymplecticTransport := by linarith
  have h_ne_zero_454 : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, first_period_eq⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have h_le_7907 : k + 2 ≤ M0 := by rw [first_period_eq]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have h_le_1485 : 1 ≤ T ^ M0 := one_le_pow₀ pol_110
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le h_le_1485 hR
  have hg0 : 0 ≤ g := by linarith
  have h_le_1198 : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ pol_110 hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have h_le_663 : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left hlo_118 h_le_1485
  have h_le_7441 : T ≤ g := by simpa using h_le_1198 1 (by omega)
  have h_loc_3913 : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := h_le_1198 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have h_loc_2417 : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ pol_110
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have h_loc_19305 : N ≤ g := hN'.trans (h_le_1198 _ (by omega))
  have h_loc_19907 : T ^ 20 ≤ g := h_le_1198 20 (by omega)
  have map_zeta_ratio : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le h_le_1699 h_le_6531
  have h_lt_325 : 0 ≤ Real.log (β * G') := Real.log_nonneg map_zeta_ratio
  have h_loc_21703 : Real.log (β * G') ≤ g := hG'.trans h_loc_19907
  have h_le_8647 : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ tot_100 ≤ g ^ (21 * tot_100 + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ tot_100 ≤ g ^ (4 * tot_100) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 tot_100
    have h3 : g ^ (4 * tot_100 + 1) = g ^ (4 * tot_100) * g := pow_succ _ _
    have h4 := hgp (4 * tot_100 + 1) (21 * tot_100 + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * tot_100))
    linarith
  have finite_module_eq : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have h_loc_17465 : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ pol_110 (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) h_loc_17465 _
        _ = (T ^ M0) ^ 2 := by rw [first_period_eq]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (h_le_1198 M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * tot_100 + 131) := finite_module_eq.trans (hgp _ _ (by omega))
  have h_loc_4302 : (N * R * T ^ 20) ^ tot_100 ≤ g ^ (3 * tot_100) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_le_8647 tot_100
  have h_le_4791 : RationalSymplecticTransport ≤ g ^ (3 * tot_100 + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ pol_110 (by rw [first_period_eq]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (h_le_1198 M0 le_rfl) 3
    have h3 := hgp (3 * tot_100) (3 * tot_100 + 3) (by omega)
    have h4 := hgp 3 (3 * tot_100 + 3) (by omega)
    have h5 : g ^ (3 * tot_100 + 4) = g ^ (3 * tot_100 + 3) * g := pow_succ _ _
    have abv_100 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * tot_100 + 3))
    linarith
  have h_le_1284 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (h_le_1198 k (by omega)) 20
  have h_loc_8817 : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ pol_110)
  have h_le_4410 : extension_set_of_finset ≤ g := (le_self_pow₀ extension_size_le (by norm_num : (10:ℕ) ≠ 0)).trans (h_lt_1085.trans h_le_7441)
  set exists_minor_with_bounded_coordinates_1 := 100 * RationalSymplecticTransport * (T ^ k) ^ 20 with hX1
  have h_le_5970 : 1 ≤ exists_minor_with_bounded_coordinates_1 := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) h_loc_8817
  have coefficient_norm_4 : Real.log exists_minor_with_bounded_coordinates_1 ≤ g ^ (3 * tot_100 + 25) := by
    calc Real.log exists_minor_with_bounded_coordinates_1 ≤ exists_minor_with_bounded_coordinates_1 := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * tot_100 + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * tot_100 + 25) := by ring
  have normalizer_reduction_1 : 0 ≤ Real.log exists_minor_with_bounded_coordinates_1 := Real.log_nonneg h_le_5970
  have analytic_geometry : 0 ≤ 100 * extension_set_of_finset * RationalSymplecticTransport * Real.log exists_minor_with_bounded_coordinates_1 := by positivity
  have hC : 100 * extension_set_of_finset * RationalSymplecticTransport * Real.log exists_minor_with_bounded_coordinates_1 ≤ g ^ (6 * tot_100 + 31) := by
    calc 100 * extension_set_of_finset * RationalSymplecticTransport * Real.log exists_minor_with_bounded_coordinates_1 ≤ g * g * g ^ (3 * tot_100 + 4) * g ^ (3 * tot_100 + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * tot_100 + 31) := by ring
  have hC' : 100 * extension_set_of_finset * RationalSymplecticTransport * Real.log exists_minor_with_bounded_coordinates_1 ≤ g ^ (21 * tot_100 + 131) := hC.trans (hgp _ _ (by omega))
  have h_loc_5615 : AnalyticParametrization ≤ g * G' + g ^ (3 * tot_100) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact h_le_1198 _ (by rw [first_period_eq]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right h_loc_19305 h_ne_zero_454, mul_le_mul_of_nonneg_left h1 h_ne_zero_1056]
  set Z := β * G' with int_109
  set w := g ^ (6 * tot_100 + 31) with hw
  have hw1 : 1 ≤ w := h_loc_2417 _
  have h_loc_18451 : g ≤ w := by simpa using hgp 1 (6 * tot_100 + 31) (by omega)
  have h_le_5053 : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right h_le_1699 h_ne_zero_454; rw [one_mul] at this; rw [int_109]; exact this
  have h_loc_1851 : β ≤ Z := by rw [int_109]; exact le_mul_of_one_le_right h_ne_zero_1056 h_le_6531
  set I := 2 * AnalyticParametrization + 2 * B₁ + 100 * extension_set_of_finset * RationalSymplecticTransport * Real.log exists_minor_with_bounded_coordinates_1 + B₂ + 3 with hI
  have imaginary_unit_cube : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul h_loc_18451 h_le_5053 h_ne_zero_454 (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul h_loc_1851 h_loc_18451 hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have spe_100 : g ^ (3 * tot_100) ≤ w := hgp _ _ (by omega)
    have finite_prime_condition_of_max_valuation_diff : g ^ 3 ≤ w := hgp _ _ (by omega)
    have integral_polynomial_hypothesis_of_aux_conditions : w ≤ w * Z := le_mul_of_one_le_right (by linarith) map_zeta_ratio
    have eval_zero_combination_eq_sq : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 map_zeta_ratio
    rw [hI]; linarith
  set Y := 100 * extension_set_of_finset * (22 * RationalSymplecticTransport + 56) * I * (T ^ k) ^ 20 with hY
  have h_le_6454 : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * extension_set_of_finset := by linarith
    have a2 : 1 ≤ 22 * RationalSymplecticTransport + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) h_loc_8817
  have h_le_854 : Y ≤ g ^ (9 * tot_100 + 59) * Z := by
    have a1 : 100 * extension_set_of_finset ≤ g * g := mul_le_mul h_loc_3913 h_le_4410 h_loc_15926 hg0
    have a2 : 22 * RationalSymplecticTransport + 56 ≤ 78 * g ^ (3 * tot_100 + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * tot_100 + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * tot_100 + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * tot_100 + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul h_loc_3913 h_loc_3913 (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * tot_100 + 59) * Z := by rw [hw]; ring
  have h_loc_3706 : Real.log Y ≤ g ^ (9 * tot_100 + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have h_le_7106 : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * tot_100 + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * tot_100 + 59) * Z) := Real.log_le_log (by linarith) h_le_854
      _ = ((9 * tot_100 + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * tot_100 + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * tot_100 + 61) := by
          have e1 : g ^ (9 * tot_100 + 61) = g ^ (9 * tot_100 + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * tot_100 + 59) * g := le_mul_of_one_le_left hg0 (h_loc_2417 _)
          have mem_subfield_of_algebraic_sequence := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * tot_100 + 59) * g)
          linarith
  have h_le_6189 : 0 ≤ Real.log Y := Real.log_nonneg h_le_6454
  have hD : 100 * extension_set_of_finset ^ 3 * (22 * RationalSymplecticTransport + 56) * Real.log Y ^ 2 ≤ g ^ (21 * tot_100 + 131) := by
    have a1 : extension_set_of_finset ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ h_loc_15926 h_le_4410 3
    have a2 : 22 * RationalSymplecticTransport + 56 ≤ 78 * g ^ (3 * tot_100 + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * tot_100 + 61)) ^ 2 := pow_le_pow_left₀ h_le_6189 h_loc_3706 2
    calc 100 * extension_set_of_finset ^ 3 * (22 * RationalSymplecticTransport + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * tot_100 + 4)) * (g ^ (9 * tot_100 + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * tot_100 + 130) := by ring
      _ ≤ g * g ^ (21 * tot_100 + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * tot_100 + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have h_loc_7801 : 1 ≤ M0 := by omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (M0 + 1) * (21 * tot_100 + 132) ≤ c := by
    have e : 1000 * (tot_100 + 2) * (k + 2) * (c₁ + 2) = 1000 * (tot_100 + 2) * M0 := by rw [first_period_eq]; ring
    rw [e] at hc
    exact uni_113 h_loc_7801 hc
  have hfin : g ^ (21 * tot_100 + 132) ≤ β := by
    have h : (g ^ (21 * tot_100 + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * tot_100 + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * tot_100 + 132)) * (R ^ c) ^ (21 * tot_100 + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * tot_100 + 132)) * β ^ (21 * tot_100 + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * tot_100 + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ h_le_1699 parabolic_lie_automorphism_exp_of_nilpotent_ad
    exact (pow_le_pow_iff_left₀ (by positivity) h_ne_zero_1056 hc0).1 h
  have h4 : 4 * g ^ (21 * tot_100 + 131) ≤ g ^ (21 * tot_100 + 132) := by
    have e : g ^ (21 * tot_100 + 132) = g ^ (21 * tot_100 + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * tot_100 + 131))
    linarith
  have h_loc_5238 : β ≤ N * β := le_mul_of_one_le_left h_ne_zero_1056 hN1
  linarith

end com_125.Field.Quantitative_1.LogarithmicComparison
