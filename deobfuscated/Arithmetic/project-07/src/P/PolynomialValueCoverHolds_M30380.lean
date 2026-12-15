module
public import P.ExistsQuarticDuplicationMatrix_M46702
public import P.ExistsNonzeroIntegerSpecialization_M54226
public import P.AevalMonicQuadratic_M34344

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial PolynomialCoordinates_3

theorem polynomial_value_cover_holds : polynomial_value_cover := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := exists_lower_degree_remainder f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', h_exists_163, h_mem_1613, hfix, hsum, height_bound_prod⟩ := exists_quadratic_conjugation a ha
  have hq : map (algebraMap ℚ K) (exists_diagonal_ad_basis a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [exists_diagonal_ad_basis, map_add, map_mul, map_pow, map_X, map_C, h1, ← height_bound_prod]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases exists_quartic_duplication_matrix τ α α' hαα' h_exists_163 h_mem_1613 hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, h_le_515, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with h_loc_22285
    have hj : Function.Injective j := j.injective
    have h_ne_28 : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans h_ne_28.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, map_bivariate_affine_substitution, h_ne_28]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact h_le_515
    · rw [support_map_of_injective _ hj]; exact hlt

end w_arith.Deduction_1.BinaryValues_1
