module
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisFamily

theorem degree_parameter_bound_2 {T β Y extension_set_of_finset q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (h_ne_85 : 1 ≤ extension_set_of_finset) (extension_size_le : extension_set_of_finset ≤ T) (tangent_size_one_of_height_axioms : 1 ≤ q) (hq : q ≤ T) (exists_normalized_moment_derivative : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← h_arg_4920] at hM
  have h_loc_17789 : T ≤ B := by rw [h_arg_4920]; nlinarith
  have h_le_7586 : β ≤ B := by rw [h_arg_4920]; nlinarith
  have h_le_3144 : 100 ≤ B := le_trans hT h_loc_17789
  have hB1 : 1 ≤ B := by linarith
  have h_mem_356 : extension_set_of_finset ≤ B := extension_size_le.trans h_loc_17789
  have h_loc_18040 : q ≤ B := hq.trans h_loc_17789
  have h_loc_15222 : d ≤ B := hd.trans h_loc_17789
  have h_loc_5131 : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have h_loc_9582 : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h_loc_13118 : 1 ≤ Y ^ n := one_le_pow₀ hY
  have dimension_eq : T * ((T ^ 20) ^ c₁ * (extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have h_loc_7286 : (T * ((T ^ 20) ^ c₁ * (extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) dimension_eq _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have h_mem_2083 : β * T ^ 20 ≤ B ^ 20 := by
    rw [h_arg_4920, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by norm_num)
  have hP : 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ (20 * c₁ + 4) := by
    calc 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ 2 * B * B * (B ^ 20) ^ c₁ := by
          gcongr
      _ = B ^ (20 * c₁ + 4) := by ring
  have hk : B ^ (20 * c₁ + 4) + 1 ≤ B ^ (20 * c₁ + 5) := by
    have h1 : 1 ≤ B ^ (20 * c₁ + 4) := one_le_pow₀ hB1
    have h2 : B ^ (20 * c₁ + 5) = B ^ (20 * c₁ + 4) * B := by ring
    rw [h2]
    nlinarith
  have dimension_eq_1 : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have polynomial_data_16 : extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : extension_set_of_finset ^ 4 * (extension_set_of_finset ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end com_125.Field.Quantitative_1.GaloisFamily
