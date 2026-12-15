module
public import P.ExistsUniformIntegerObservable_M14601
public import P.NumberFieldCoordinateConditions_M14197
public import P.UniformizationPairIff_M90663

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem residue_concentration_of_scale_bound {ω : indexed_polynomial_family_parameter_condition} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (h_loc_6240 : S ^ 5 ≤ (Y : ℝ)) (h_loc_5707 : ω.complex_realization_condition Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    galois_congruence_condition ω S n (locus_weight_pair Y N') (Y * N') Y := by
  have h_mem_1528 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_le_5311 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := exists_uniform_integer_observable hY hN (N' := N')
    exact ⟨X, hX, by simp [locus_weight_pair, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := reindex_integer_coordinate_eq_neg hY hN (N' := N')
    exact ⟨g, by simpa [locus_weight_pair] using hg₁, by simpa [locus_weight_pair] using hg₂⟩
  · intro P hP
    obtain ⟨h_loc_12612, h_loc_19448⟩ := h_loc_5707 P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have h_lt_117 : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have h_lt_248 : (1 : ℝ) ≤ 2 * Y := by linarith
      have h_loc_10654 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_loc_10654 ▸ hq
      have h_le_1119 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have hlo_102 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ h_lt_248 (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans hlo_102
          nlinarith
        exact_mod_cast h_mem_1963.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := derivation_residue_error_estimate (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ h_lt_117) hmN (N' := N')
      have hlo_101 : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ local_component_lifting S := by
        have h_loc_9766 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h_loc_6240 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have h_le_83 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [h_le_83] at hlo_102
          nlinarith [pow_pos h_mem_1528 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [local_component_lifting, div_le_iff₀ h_le_1119]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left h_loc_9766 (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨uniformization_pair_iff.2 hU, ?_⟩, by simpa [locus_weight_pair] using hI⟩
      intro α
      fin_cases α
      · simpa [locus_weight_pair] using he₁.trans (by exact_mod_cast hlo_101)
      · simpa [locus_weight_pair] using he₂.trans (by exact_mod_cast hlo_101)

end com_125
