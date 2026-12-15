import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsMonicDivisionDegreeBound_M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open Polynomial IntermediateField

noncomputable section

namespace WeierstrassHeights

theorem elliptic_log_estimate : log_six_mul_le_rpow_bound := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem affine_height_nonneg_2 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeight_1 x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem exists_curve_variable_change {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (IterateGrowthBounds : WeierstrassCurve.VariableChange F), IterateGrowthBounds • E = MarkedLabel l := by
  have hlo_173 : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [hlo_173]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have has_deriv_at_linear_mul_difference : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, intertwine_transformed_operator⟩ := IsAlgClosed.exists_root _ (by rw [has_deriv_at_linear_mul_difference]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at intertwine_transformed_operator
  obtain ⟨spe_100, h_loc_4200⟩ : ∃ spe_100 : F, spe_100 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have polynomial_differentiation : E.a₂ = -(e1 + e2 + spe_100) - E.a₁ ^ 2 / 4 := by rw [h_loc_4200]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * spe_100 + e2 * spe_100) - E.a₁ * E.a₃ / 2 := by
    rw [h_loc_4200]; linear_combination intertwine_transformed_operator
  have h_loc_15258 : E.a₆ = -(e1 * e2 * spe_100) - E.a₃ ^ 2 / 4 := by
    rw [h_loc_4200]; linear_combination he1 - e1 * intertwine_transformed_operator
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - spe_100) * (e2 - spe_100)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, polynomial_differentiation, ha4, h_loc_15258]
    ring
  have h_ne_zero_829 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply h_ne_zero_829
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have h_loc_21604 : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst h_loc_21604
  refine ⟨(spe_100 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, MarkedLabel]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, MarkedLabel, exists_adjoin_generator_smul_sq, Units.val_inv_eq_inv_val,
      Units.val_mk0, polynomial_differentiation]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, MarkedLabel]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, MarkedLabel, Units.val_inv_eq_inv_val,
      Units.val_mk0, polynomial_differentiation, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, MarkedLabel, Units.val_inv_eq_inv_val,
      Units.val_mk0, polynomial_differentiation, ha4, h_loc_15258]
    field_simp
    ring

theorem weierstrass_degree_le (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ ceil_scaled_log_height_bound d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with h_loc_21112
  have h_mem_828 : (d : ℝ) ≤ X := by rw [h_loc_21112]; nlinarith
  have hX : 1 ≤ X := le_trans hd' h_mem_828
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | h_le_1119
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have h_loc_2785 : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have exh_100 : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have h_loc_20584 : 1 ≤ X * u := by nlinarith
  have h_loc_241 : A ≤ 1011960000 * (X * u) := by
    have evr_100 : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have blm_100 : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left evr_100 (by positivity)
    have def_100 : (d : ℝ) * u ≤ X * u := by nlinarith
    have par_102 : X ≤ X * u := by nlinarith
    have auxiliary_height_bound : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [h_loc_21112]; ring
    linarith
  have hell : ((ceil_scaled_log_height_bound d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((ceil_scaled_log_height_bound d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold ceil_scaled_log_height_bound
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le h_loc_241 (by positivity)
    nlinarith
  have log_size_le : (N : ℝ) ≤ ((ceil_scaled_log_height_bound d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [h_loc_2785]; exact le_trans log_size_le (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := h_loc_2785.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem exists_weierstrass_parameter {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, weierstrass_point_condition_2 W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, IterateGrowthBounds, h⟩ := exists_curve_variable_change (W.baseChange (AlgebraicClosure K))
  exact ⟨l, IterateGrowthBounds, h⟩

end WeierstrassHeights

theorem weierstrass_log_bound_3 : log_six_mul_le_rpow_bound := WeierstrassHeights.elliptic_log_estimate

theorem valuation_property_of_finite_bounds : SiegelGeneratorStep := by
  intro hIE h_loc_12207 _ K _ _ W _ N commute_adjoin_of_commute_pow aev_102
  obtain ⟨l, h_loc_1720⟩ := WeierstrassHeights.exists_weierstrass_parameter W
  exact WeierstrassHeights.weierstrass_degree_le _ _ _ _ Module.finrank_pos (WeierstrassHeights.affine_height_nonneg_2 _)
    (h_loc_12207 K W l h_loc_1720) (hIE K W N l h_loc_1720 commute_adjoin_of_commute_pow aev_102)

end

end residue_matrix_condition_6.WeierstrassPolynomials_1
