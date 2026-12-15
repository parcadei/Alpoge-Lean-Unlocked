module

public import P.HeightOneBoundScaled_M88427

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module Height RealPolynomialCoordinates

theorem dedekind_number_field_estimate_6 : uniform_height_bound_of_pullback_bounds := by
  intro M₁ C₁ D ValuationPullbackBounds hT hA hB g n
  obtain ⟨hM₁, h_le_1198⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have h_loc_9582 : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, h_le_986, hfac, combine_arithmetic_bounds⟩ :=
    hA g M hM h_loc_9582 d K X S σ U t u hK hX hlo_168 parabolic_lie_automorphism_exp_of_nilpotent_ad
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_le_986, hfac, ?_⟩
  have hθ := h_le_1198 M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK h_le_986 S combine_arithmetic_bounds
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have bounded_field_representation_one : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set differential_continuity_condition_35 : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with h_le_3236
  have h_le_7483 : differential_continuity_condition_35 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), differential_continuity_condition_35 k := by
    have b : differential_continuity_condition_35 (finrank ℚ L) / finrank ℚ L ≤ differential_continuity_condition_35 (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) bounded_field_representation_one
    have c : differential_continuity_condition_35 (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), differential_continuity_condition_35 k :=
      Finset.single_le_sum (f := differential_continuity_condition_35) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_986))
    linarith
  have has_independent_restrictions : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have h_loc_10794 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        differential_continuity_condition_35 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [h_le_3236] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc has_independent_restrictions
  unfold valuation_pullback_constant
  simp only [h_le_3236] at h_le_7483 h_loc_10794
  nlinarith

end w_arith.AbelianHeights_1
