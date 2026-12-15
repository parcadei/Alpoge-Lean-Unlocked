module
public import P.AbsBoundsOfSignedBounds_M33148
public import P.ExistsDyadicInterval_M24290

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace MultivariatePolynomial_1
open MvPolynomial

theorem lattice_rectangle_count (a : ℝ) (ha : Irrational a) (exists_weighted_homogeneous_monic_relation : (minpoly ℚ a).natDegree = 2)
    (h_loc_24899 : uniform_polynomial_value_condition) : ∃ CompatibleRealComplexCoordinates : ℝ, 0 ≤ CompatibleRealComplexCoordinates ∧ ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ CompatibleRealComplexCoordinates * (1 + l * (w + w)) := by
  obtain ⟨CompatibleRealComplexCoordinates, projective_scalar_extension⟩ := h_loc_24899 a 1 ha (by rw [exists_weighted_homogeneous_monic_relation])
  have hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ CompatibleRealComplexCoordinates * (1 + l * (w + w)) := by
    intro s t w l T hw hl hT
    have h := projective_scalar_extension s t w l T hw hl hT
    simpa using h
  refine ⟨CompatibleRealComplexCoordinates, ?_, hR⟩
  have h := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
  simpa using h

theorem shifted_linear_error_le (a b κ B u v : ℝ) (wed_100 : v ≤ 2 * B) (hκ : 0 ≤ κ) (hu : |u - a * v| ≤ κ * v) :
    |u - a * v - b| ≤ 2 * κ * B + |b| := by
  have h1 : |u - a * v - b| ≤ |u - a * v| + |b| := abs_sub _ _
  nlinarith

theorem count_1 (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ BoundedProjectionData Γ : ℝ) (hk : 2 ≤ k)
    (ha : Irrational a) (exists_weighted_homogeneous_monic_relation : (minpoly ℚ a).natDegree = 2) (eventually_det_norm_controls_sum : a' ≠ a) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 4) (h_loc_24204 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (height_bound_scaled_monomial : coordinate_gap_bound_of_derivative_bound) (h_loc_24899 : uniform_polynomial_value_condition) :
    ∃ C : ℝ, ∀ (y B : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → 1 ≤ B →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ BoundedProjectionData * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49) →
      (T.card : ℝ) ≤ C * y ^ 42 := by
  obtain ⟨CompatibleRealComplexCoordinates, h_arg_1616, hR⟩ := lattice_rectangle_count a ha exists_weighted_homogeneous_monic_relation h_loc_24899
  obtain ⟨K, B₀, has_scaled_derivative_denominators, hK, hcc⟩ :=
    polynomial_strip_bound F k a b a' b' κ BoundedProjectionData Γ CompatibleRealComplexCoordinates hk eventually_det_norm_controls_sum hκ hκ₁ h_loc_24204 hsupp htop height_bound_scaled_monomial hR
  obtain ⟨C₄, h_loc_13704⟩ := exists_dyadic_cutoff (BoundedProjectionData / K) 17
  have h_le_2806 : 1 ≤ C₄ := by
    obtain ⟨J, -, blo_104⟩ := h_loc_13704 1 le_rfl
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    linarith
  set l₀ : ℝ := max 1 B₀ with hl₀
  set w₀ : ℝ := 2 * κ * l₀ + |b| with hw₀
  have h_le_6053 : 1 ≤ l₀ := le_max_left _ _
  have h_le_1596 : 0 ≤ w₀ := by positivity
  set A₁ : ℝ := CompatibleRealComplexCoordinates * (1 + l₀ * (w₀ + w₀))
  set A₂ : ℝ := CompatibleRealComplexCoordinates * (1 + 2 * K)
  set A₃ : ℝ := 2 * C₄ * max has_scaled_derivative_denominators 0
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have h_loc_3071 : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, fun y B T hy hB hT => ?_⟩
  have hy0 : 0 < y := by linarith
  have h_le_7236 : 1 ≤ y ^ 42 := one_le_pow₀ hy
  have hB0 : 0 < B := by linarith
  by_cases hBs : B < B₀
  · have h1 : (T.card : ℝ) ≤ A₁ := by
      refine hR b (3 * B / 2) w₀ l₀ T h_le_1596 h_le_6053 fun z hz => ?_
      obtain ⟨h1, h2, h3, -⟩ := hT z hz
      have hs := shifted_linear_error_le a b κ B z.1 z.2 h2 hκ.le h3
      have h_loc_5694 : B ≤ l₀ := le_trans hBs.le (le_max_right _ _)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · push Not at hBs
    obtain ⟨J, hJ1, hJ2⟩ := h_loc_13704 y hy
    have h_loc_3717 : 0 < K * y ^ 32 := by positivity
    have h_ne_zero_819 : 0 < K * y ^ 32 / B := by positivity
    have h_loc_3471 := card_le_sum_dyadic_bounds T (fun z => (z.1 : ℝ) - a * z.2 - b) (K * y ^ 32 / B)
      (CompatibleRealComplexCoordinates * (1 + 2 * K * y ^ 32)) (max has_scaled_derivative_denominators 0 * y ^ 41) J h_ne_zero_819 ?_ ?_ ?_
    · have blo_104 : ((J : ℝ) + 1) ≤ C₄ * y := hJ2
      have h_le_3828 : y ^ 32 ≤ y ^ 42 := pow_le_pow_right₀ hy (by norm_num)
      have hQ : 0 ≤ max has_scaled_derivative_denominators 0 * y ^ 41 := by positivity
      have e1 : CompatibleRealComplexCoordinates * (1 + 2 * K * y ^ 32) ≤ A₂ * y ^ 42 := by
        have : 1 + 2 * K * y ^ 32 ≤ (1 + 2 * K) * y ^ 42 := by nlinarith
        calc CompatibleRealComplexCoordinates * (1 + 2 * K * y ^ 32) ≤ CompatibleRealComplexCoordinates * ((1 + 2 * K) * y ^ 42) :=
              mul_le_mul_of_nonneg_left this h_arg_1616
          _ = A₂ * y ^ 42 := by ring
      have e2 : 2 * ((J : ℝ) + 1) * (max has_scaled_derivative_denominators 0 * y ^ 41) ≤ A₃ * y ^ 42 := by
        calc 2 * ((J : ℝ) + 1) * (max has_scaled_derivative_denominators 0 * y ^ 41) ≤ 2 * (C₄ * y) * (max has_scaled_derivative_denominators 0 * y ^ 41) := by
              gcongr
          _ = A₃ * y ^ 42 := by ring
      have spe_100 : 0 ≤ A₁ * y ^ 42 := by positivity
      calc (T.card : ℝ) ≤ CompatibleRealComplexCoordinates * (1 + 2 * K * y ^ 32) + 2 * ((J : ℝ) + 1) * (max has_scaled_derivative_denominators 0 * y ^ 41) := by
            exact_mod_cast h_loc_3471
        _ ≤ (A₁ + A₂ + A₃) * y ^ 42 := by nlinarith
    · intro z hz
      obtain ⟨h1, -, -, h4, -⟩ := hT z hz
      have wed_100 : (0 : ℝ) < z.2 := by linarith
      have hCs : 0 ≤ BoundedProjectionData * y ^ 49 := le_trans (by positivity) h4
      rw [show K * y ^ 32 / B * 2 ^ (J + 1) = K * y ^ 32 * 2 ^ (J + 1) / B by ring, lt_div_iff₀ hB0]
      have e1 : |(z.1 : ℝ) - a * z.2 - b| * B ≤ BoundedProjectionData * y ^ 49 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h4
      have e2 : BoundedProjectionData * y ^ 49 = BoundedProjectionData / K * y ^ 17 * (K * y ^ 32) := by
        field_simp
      have spe_100 : BoundedProjectionData / K * y ^ 17 * (K * y ^ 32) < 2 ^ (J + 1) * (K * y ^ 32) :=
        mul_lt_mul_of_pos_right hJ1 h_loc_3717
      linarith
    · refine le_trans (hR b (3 * B / 2) (K * y ^ 32 / B) B _ h_ne_zero_819.le hB fun z hz => ?_) (le_of_eq ?_)
      · rw [Finset.mem_filter] at hz
        obtain ⟨h1, h2, -⟩ := hT z hz.1
        refine ⟨hz.2.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith
      · congr 1
        field_simp
        ring
    · intro σ hσ
      constructor
      · refine le_trans (hcc y B σ 1 _ hy hBs hB hσ (Or.inl rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _
      · refine le_trans (hcc y B σ (-1) _ hy hBs hB hσ (Or.inr rfl) fun z hz => ?_) ?_
        · rw [Finset.mem_filter] at hz
          obtain ⟨h1, h2, h3, h4, h5⟩ := hT z hz.1
          exact ⟨h1, h2, h3, h4, h5, by linarith [hz.2.1], by linarith [hz.2.2]⟩
        · gcongr
          exact le_max_left _ _

end MultivariatePolynomial_1
end w_arith.Deduction_1.BinaryValues_1
