module
public import P.HomogeneousVanishingBound_M88718
public import P.AbsTransformPolynomialAtlasLe_M83029

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1.IntegerSeparation
open MvPolynomial

def bivariate_weight_1 (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def indexed_polynomial_coeff (g : BinaryPolynomial_1) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem bivariate_weight_ideal_condition (r : ℝ) : iterated_polynomial_condition_1 (bivariate_weight_1 r) 54 := by
  intro i j h
  simp only [bivariate_weight_1] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem eval_bivariate_weight (r u v : ℝ) : bivariate_series_value (bivariate_weight_1 r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [bivariate_series_value, bivariate_weight_1, Finset.sum_range_succ]
  ring

theorem bivariate_weight_linear_first (r u v : ℝ) :
    transform_polynomial_atlas (bivariate_weight_1 r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [transform_polynomial_atlas, bivariate_weight_1, Finset.sum_range_succ]

theorem vertical_coefficient_bivariate_weight (r u v : ℝ) :
    transform_polynomial_atlas (bivariate_weight_1 r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [transform_polynomial_atlas, bivariate_weight_1, Finset.sum_range_succ]
  ring

theorem bivariate_weight_quadratic_first (r u v : ℝ) :
    transform_polynomial_atlas (bivariate_weight_1 r) 2 0 u v = 3 * u * v := by
  simp [transform_polynomial_atlas, bivariate_weight_1, Finset.sum_range_succ]

theorem bivariate_weight_mixed_coeff (r u v : ℝ) :
    transform_polynomial_atlas (bivariate_weight_1 r) 1 1 u v = 3 * u ^ 2 := by
  simp [transform_polynomial_atlas, bivariate_weight_1, Finset.sum_range_succ]

theorem bivariate_weight_quadratic_second (r u v : ℝ) :
    transform_polynomial_atlas (bivariate_weight_1 r) 0 2 u v = -(3 * r * v) := by
  simp only [transform_polynomial_atlas, bivariate_weight_1, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem single_pair_coordinates (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem ideal_condition_of_weighted_support {g : BinaryPolynomial_1} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    iterated_polynomial_condition_1 (indexed_polynomial_coeff g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [indexed_polynomial_coeff, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := single_pair_coordinates i j
  rw [h0, h1] at hm
  omega

theorem binary_eval_eq_bounded_double_sum {g : BinaryPolynomial_1} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (single_pair_coordinates _ _).1, (single_pair_coordinates _ _).2] at h0 h1
    exact Prod.ext h0 h1
  have hsub : g.support ⊆ (Finset.range 5 ×ˢ Finset.range 4).image e := by
    intro m hm
    have := hg m hm
    refine Finset.mem_image.mpr ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext k
      fin_cases k <;> simp [e]
  rw [MvPolynomial.eval_eq', ← Finset.sum_product' (f := fun i j =>
    g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j)]
  rw [Finset.sum_subset hsub, Finset.sum_image he]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, Fin.prod_univ_two, (single_pair_coordinates _ _).1,
      (single_pair_coordinates _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem transfer_of_surjective_reindexing {g : BinaryPolynomial_1} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      bivariate_series_value (bivariate_weight_1 r + indexed_polynomial_coeff g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [bivariate_series_add, eval_bivariate_weight]
  have com_102 : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [com_102, binary_eval_eq_bounded_double_sum hg]
  simp only [bivariate_series_value, indexed_polynomial_coeff]
  push_cast
  ring

def admissible_real_parameters (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem abs_le_of_scaled_bounds {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem admissible_real_parameters.abs_coeff_le_norm_sum {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : admissible_real_parameters e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨abs_le_of_scaled_bounds he (pow_nonneg hs0 _) h.1 h.2.1,
    abs_le_of_scaled_bounds he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem cubic_error_of_series_bound {γ : ℕ → ℕ → ℝ} (hγ : iterated_polynomial_condition_1 γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → admissible_real_parameters e s u v → |bivariate_series_value (bivariate_weight_1 r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with h_loc_10744
  set B : ℝ := homogeneous_coefficient_bound γ * K ^ 7 with h_arg_4920
  refine ⟨(1 + B) / e, fun s u v hs height_bound_scaled_monomial com_102 => ?_⟩
  obtain ⟨hu, wed_100⟩ := height_bound_scaled_monomial.abs_coeff_le_norm_sum he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |bivariate_series_value γ u v| ≤ B * s ^ 48 := by
    have := abs_transform_polynomial_atlas_le hγ 0 0 hK hs hu wed_100
    simpa [transform_zero_zero, h_arg_4920] using this
  have hsplit : bivariate_series_value (bivariate_weight_1 r + γ) u v = v * (u ^ 3 - r * v ^ 2) + bivariate_series_value γ u v := by
    rw [bivariate_series_add, eval_bivariate_weight]
    ring
  have hs0 : 0 < s := by linarith
  have uniform_points_of_dehomogenization : 0 < e * s ^ 18 := by positivity
  have height_cons_one_le_sum : 0 < v := lt_of_lt_of_le uniform_points_of_dehomogenization height_bound_scaled_monomial.2.2.1
  have h_loc_8971 : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have h_loc_3471 : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |bivariate_series_value (bivariate_weight_1 r + γ) u v| + |bivariate_series_value γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = bivariate_series_value (bivariate_weight_1 r + γ) u v - bivariate_series_value γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos height_cons_one_le_sum] at habs
    linarith
  have hei_109 : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right height_bound_scaled_monomial.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have local_valuation_transfer_of_variable_family : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [local_valuation_transfer_of_variable_family]
    linarith
  exact le_of_mul_le_mul_right hgoal uniform_points_of_dehomogenization

end w_arith.Deduction_1.BinaryValues_1.IntegerSeparation
