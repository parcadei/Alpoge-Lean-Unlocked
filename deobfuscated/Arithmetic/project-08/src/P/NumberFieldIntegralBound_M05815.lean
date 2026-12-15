module
public import P.ExistsDiagonalSpecialization_M95341
public import P.HeightMulLe_M03760
public import P.RegularPointCoordinateRelation_M53315

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private theorem linear_inequality_bound {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have h_le_936 : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have h_loc_10578 : 0 ≤ U := div_nonneg hH hK0.le
  rw [h_le_936] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg h_loc_10578 (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem number_field_integral_bound_1 : integral_height_condition_10 := by
  intro hloc _ h_loc_9557 N Q err hlo_133 k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (five_coordinates_2 a p.1 p.2, five_coordinate_row a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have h_loc_9241 : ∀ q ∈ T', polynomial_direction_condition_2 four_integer_relations (five_coefficients a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact weierstrass_coordinate_identity c (hT p hpT).1 hy
  have h_loc_17519 : point_set_condition (N g) T' := by
    intro H hH exists_weighted_homogeneous_monic_relation
    obtain ⟨P, hP0, hPdeg, h_loc_20946⟩ := exists_diagonal_specialization H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      exists_regular_nonvanishing_point hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : five_coordinates_2 a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← h_loc_20946]
    exact hPp
  have h_loc_5804 : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, h_le_2918, h_loc_18716⟩ := hlo_133 g (Fin 5) Unit (Fin 4) four_integer_relations h_loc_5804
    (coordinate_polynomial_bounded (by omega)) F hQ (five_coefficients a b c) T' h_loc_9241 h_loc_17519
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := h_le_2918
  refine ⟨p, hpT, ?_⟩
  have h_loc_11649 := (hT p hpT).1
  have h_loc_7383 := regular_point_coordinate_relation hloc hc hΔ h_loc_11649 hx hy hdy hx1 hy1
    (fun w abv_100 h_loc_8932 ha hb hD => (hT p hpT).2 w abv_100 h_loc_8932 ha hb hD) h_loc_18716
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ has_matrix_derivative_at_ratio.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) has_matrix_derivative_at_ratio.le
  have hsum := coordinate_height_le_1 a b c p.1 p.2
  have hxy := (h_loc_9557 F a b p.1 p.2 h_loc_11649 hΔ).1
  simp only [hl, ← Finset.mul_sum] at h_loc_7383
  set S := ∑ j, ht (five_coefficients a b c j) + ∑ l, ht (five_coordinates_2 a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have first_period_eq : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) has_matrix_derivative_at_ratio.le).trans
    (div_le_self first_period_eq exists_normalized_moment_derivative)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (five_coefficients a b c j) +
      finrank ℚ F * ∑ l, ht (five_coordinates_2 a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at h_loc_7383
  have h_loc_8429 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have h_le_7875 : S ≤ 405 * (ht a + ht b + ht c) + 400 * weighted_coordinate_sum a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have h_lt_593 : 0 < (g : ℝ) + 1 := by positivity
  have h_loc_3471 : weighted_coordinate_sum a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * weighted_coordinate_sum a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← h_loc_8429]
    calc weighted_coordinate_sum a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := h_loc_7383
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h_le_7875 h_lt_593.le) hed
  have hfin := linear_inequality_bound (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) first_period_eq
    (by have := k.cast_nonneg (α := ℝ); linarith) h_loc_3471
  rwa [hM, he, hg] at hfin

end Corollaries_1.Integral
