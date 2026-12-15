module
public import P.CombinedGrowthBound_M05358

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1

theorem specialization_of_expansion (hR : integer_set_card_bound_of_degree_bound) (hE : integer_set_card_bound_of_scale_bound) (hH : integer_set_card_bound_of_size_bound) :
    multivariate_specialization_property := by
  intro M K₀ K₁ U hM hK₀ hK₁ hU n m hm X hX I T exists_weighted_homogeneous_monic_relation hdim hT
  obtain ⟨P, h_loc_6248, hP⟩ := hM n m hm X hX I T exists_weighted_homogeneous_monic_relation hdim hT
  have h_le_6454 : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have h_mem_1528 : 0 ≤ X ^ (1 / (n + 1) : ℝ) := zero_le_one.trans h_le_6454
  have ha : (0 : ℝ) ≤ M n := by positivity
  have hb : (0 : ℝ) ≤ M n * (M n * K₀ (2 * (n + 1) * M n)) := by positivity
  have he : (0 : ℝ) ≤ M n * K₁ ((n + 1) * M n) := by positivity
  have hu : (0 : ℝ) ≤ M n * U (M n) := by positivity
  have h_loc_8839 : ∀ j, ((P j).card : ℝ) ≤ ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
      M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left h_le_6454 ha
    have h2 := mul_le_mul_of_nonneg_left h_le_6454 hu
    have h3 := mul_nonneg hb h_mem_1528
    have h4 := mul_nonneg he h_mem_1528
    have h5 := mul_nonneg hu h_mem_1528
    have abv_100 := mul_nonneg ha h_mem_1528
    rcases hP j with h | h | h | h
    · have hc : ((P j).card : ℝ) ≤ M n := by exact_mod_cast h
      nlinarith
    · have hc := hR K₀ m (M n) n X (P j) hK₀ hX h
      nlinarith
    · have hc := hE K₁ m (M n) n X (P j) hK₁ hX h
      nlinarith
    · have hc : ((P j).card : ℝ) ≤ M n * U (M n) := by exact_mod_cast hH U m (M n) (P j) hU h
      nlinarith
  have hcard : (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h_loc_6248).trans Finset.card_biUnion_le
  calc (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := hcard
    _ ≤ ∑ _j : Fin (M n), ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
        M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) :=
      Finset.sum_le_sum fun j _ => h_loc_8839 j
    _ = (combined_growth_bound_1 M K₀ K₁ U n : ℝ) * X ^ (1 / (n + 1) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, combined_growth_bound_1]
      push_cast
      ring

end w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1
