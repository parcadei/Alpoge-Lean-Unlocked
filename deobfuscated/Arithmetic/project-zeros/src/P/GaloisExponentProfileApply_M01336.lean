module

public import P.GaloisSupportBounds_M50414

@[expose] public section

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisGroup

open com_125 com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem galois_exponent_profile_apply {ι : Type} [Fintype ι] [DecidableEq ι] (D : IndexedGrowthParameters F) {h_loc_4083 K0 : ℕ} {η β₀ : ℝ}
    (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (n : growth_parameter_space D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = scaled_pair_sum k
    · simp only [galois_exponent_profile, hτ, ↓reduceIte]
      exact h_loc_2816.standard_growth_le _ _ _
    · simp only [galois_exponent_profile, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [galois_exponent_profile]
    exact h_loc_2816.aux_index_le _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem galois_interval_index_bound {ι : Type} [Fintype ι] [DecidableEq ι] (D : IndexedGrowthParameters F) {h_loc_4083 K0 : ℕ} {η β₀ : ℝ}
    (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (n : growth_parameter_space D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : h_loc_4083 ≤ j) : galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = scaled_pair_sum k
    · simp only [galois_exponent_profile, hτ, ↓reduceIte, aeval_map_subring]
      by_contra eva_108
      have := (h_loc_2816.g_supp _ _ _ eva_108).1
      omega
    · simp only [galois_exponent_profile, hτ, ↓reduceIte]
  · simp only [galois_exponent_profile, aeval_map_subring]
    by_contra eva_108
    have := (h_loc_2816.support_index_bounds _ _ _ _ eva_108).1
    omega

omit [IsGalois ℚ L] in
theorem galois_interval_weight_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (D : IndexedGrowthParameters F) (h_loc_4083 : ℕ) (η : ℝ)
    (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ galois_weight_function L D h_loc_4083 η scaled_pair_sum num start τ u := by
  unfold galois_weight_function scaled_interval_sum
  apply Finset.sum_nonneg
  intro i _
  unfold distance_sq_extrapolation_bound
  split_ifs
  · simp only [polynomial_representation_bound]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [option_extend_zero, galois_coordinate_value]
  · exact le_rfl

end ExtendedRiemannHypothesis_1.NumberFieldGaloisGroup
