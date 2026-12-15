module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

variable {p : ℕ} [Fact p.Prime]

private lemma padic_pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma prime_dvd_iff_one_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← padic_pow_dvd_iff_le_valuation hx, pow_one]

theorem prime_ideal_curve_condition : padic_divisibility_condition := by
  intro hAdd projective_coordinate h_arg_10377 p _ hp W κ hΔ hW
  have hdvd := padic_pow_dvd_iff_le_valuation hΔ
  have h_loc_21841 := prime_dvd_iff_one_le_valuation hΔ
  match κ, hW with
  | .h_arg_4673 n, ⟨hn, hn', hc⟩ =>
    have wed_100 : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [h_loc_21841] at h
      simp only [SzpiroCase.reduction_multiplicity]
      omega
    · rw [h_loc_21841] at h
      simp only [SzpiroCase.reduction_multiplicity]
      omega
    · rw [h_loc_21841] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .h_arg_5960 (n + 1), ⟨h_loc_5865, h_loc_8331⟩ =>
    obtain ⟨hc₄, wed_100⟩ := projective_coordinate p hp W (n + 1) (by omega) hΔ h_loc_5865 h_loc_8331
    have h3 := (h_arg_10377 p W (n + 1) (by omega) h_loc_5865).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [h_loc_21841] at h
      omega
    · simp only [SzpiroCase.reduction_multiplicity]
      omega
  | .h_arg_5960 0, hW => ?_
  | .h_arg_11857, hW => ?_
  | .h_arg_12436, hW => ?_
  | .h_arg_4618, hW => ?_
  | .h_arg_2413, hW => ?_
  | .h_arg_3775, hW => ?_
  | .h_arg_14552, hW => ?_
  all_goals
    obtain ⟨hc₄, wed_100⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [SzpiroCase.reduction_multiplicity] at wed_100 ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [h_loc_21841] at h
      omega

end Corollaries_1.ConductorCount_1
