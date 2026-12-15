import Mathlib
import P.WeierstrassMarkedValueRelation_M34468
import P.ValuationNatEqPrimeZpow_M92771

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

theorem algebraic_torsion_coordinate (l : ℂ) (hl : IsAlgebraic ℚ l) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    (T : (MarkedLabel l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (adj_101 : T ≠ 0) :
    IsAlgebraic ℚ (definable_exists_of_reindexing T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : definable_exists_of_reindexing T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, h_subset_63, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have h_le_8551 : l ∈ V := h_subset_63 (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := h_subset_63 (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have form_nonneg_of_mem : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_loc_22563 : ((n : ℂ))⁻¹ ∈ V := h_subset_63 (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, h_loc_22563⟩, by ext; simp [form_nonneg_of_mem], by ext; simp [form_nonneg_of_mem]⟩
  have h_loc_21870 : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have h_ne_zero_17 : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr h_le_8551
  have h := residue_matrix_condition_6.C.valuation_group_criterion ℂ V.ValueGroup V.valuation l hlo_200 level_ne_one T n hn hT adj_101
  rw [h_loc_21870, one_pow, mul_one, max_eq_left h_ne_zero_17] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section TranscendentalPlaceData

variable (l r s m : ℂ)

theorem linear_factor_product_identity_1 (x1 deformed_anticommutator cubic_parameter_bound ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - deformed_anticommutator) * (t - cubic_parameter_bound)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * deformed_anticommutator + c - ε * (deformed_anticommutator - r)) * (L * cubic_parameter_bound + c - ε * (cubic_parameter_bound - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, exc_101⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [exc_101]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - deformed_anticommutator) * (t0 - cubic_parameter_bound) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (h_loc_17662 : ∀ x : ℂ, x ^ 3 + exists_adjoin_generator_smul_sq l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * exists_adjoin_generator_smul_sq l * r + l = 0) (hm : m ^ 2 = r - s)

include h_loc_17662 in
theorem affine_equation_factorization {x y : ℂ} (h : (MarkedLabel l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [MarkedLabel] at h
  rw [← h_loc_17662]; linear_combination h

include h_loc_17662 hd hm in
theorem nonsingular_linear_form_ne_zero {x y : ℂ} (h : (MarkedLabel l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := affine_equation_factorization l r s h_loc_17662 h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (simple_root_of_nonsingular l r h).2
  apply this
  simp only [exists_adjoin_generator_smul_sq] at hd
  linear_combination hd

def affine_point_ratio : (MarkedLabel l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include h_loc_17662 hd hm in
theorem bounded_eliminant_add (P Q : (MarkedLabel l).toAffine.Point) :
    affine_point_ratio l r m (P + Q) = affine_point_ratio l r m P * affine_point_ratio l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show affine_point_ratio l r m (0 + Q) = affine_point_ratio l r m 0 * affine_point_ratio l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show affine_point_ratio l r m (_ + 0) = _ * affine_point_ratio l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h₁ m rfl
  have n1 := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h₁ (-m) hm'
  have d2 := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h₂ m rfl
  have power_growth_estimate_of_le_pow := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (MarkedLabel l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, MarkedLabel, zero_mul, sub_zero] at hy
    subst hy
    simp only [affine_point_ratio]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h3 m rfl
    have polynomial_bound_by_sixth_power := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (MarkedLabel l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (MarkedLabel l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [affine_point_ratio]
    generalize (MarkedLabel l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 polynomial_bound_by_sixth_power hQ hy2 ⊢
    have h_loc_18248 : (MarkedLabel l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((MarkedLabel l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [MarkedLabel]; ring
    rw [h_loc_18248] at d3 polynomial_bound_by_sixth_power ⊢
    generalize (MarkedLabel l).toAffine.addX x₁ x₂ L = x₃ at d3 polynomial_bound_by_sixth_power hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, MarkedLabel, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← h_loc_17662]
      linear_combination this
    have Pm := linear_factor_product_identity_1 r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have subset_polynomial := linear_factor_product_identity_1 r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - subset_polynomial

include h_loc_17662 hd hm in
theorem weierstrass_character_nsmul (P : (MarkedLabel l).toAffine.Point) (n : ℕ) :
    affine_point_ratio l r m (n • P) = affine_point_ratio l r m P ^ n := by
  induction n with
  | zero => simp [affine_point_ratio]
  | succ k ih => rw [succ_nsmul, bounded_eliminant_add l r s m h_loc_17662 hd hm, ih, pow_succ]

include h_loc_17662 hd hm in
theorem torsion_point_integrality (hm0 : m ≠ 0) (parabolic_automorphism_of_scale : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (h_le_308 : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (MarkedLabel l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (MarkedLabel l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (MarkedLabel l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have h_le_4595 := addOrderOf_nsmul_eq_zero (Point.some x y h : (MarkedLabel l).toAffine.Point)
  have hc := weierstrass_character_nsmul l r s m h_loc_17662 hd hm (Point.some x y h) n
  rw [h_le_4595] at hc
  simp only [affine_point_ratio] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have exists_normalized_moment_derivative := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h m rfl
  have hn1 := nonsingular_linear_form_ne_zero l r s m h_loc_17662 hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := affine_equation_factorization l r s h_loc_17662 h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at exists_normalized_moment_derivative he
    have : y = 0 := by simpa using he
    apply exists_normalized_moment_derivative; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq exists_normalized_moment_derivative] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at exists_normalized_moment_derivative hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff exists_normalized_moment_derivative, sub_mul, div_mul_cancel₀ _ exists_normalized_moment_derivative, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff exists_normalized_moment_derivative, add_mul, div_mul_cancel₀ _ exists_normalized_moment_derivative, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have field_condition_of_dehomogenization_1 : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have global_bound_of_local_estimates : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp parabolic_automorphism_of_scale
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem global_bound_of_local_estimates 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp h_le_308
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [field_condition_of_dehomogenization_1]; exact mul_mem global_bound_of_local_estimates (sub_mem hxa hra)

end TranscendentalPlaceData

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

theorem weierstrass_algebraic_relation : residue_matrix_condition_6.WeierstrassPolynomials_1.U.algebraic_coordinates_of_torsion_point := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have complex_cancellation : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have uniform_matrix_estimate_of_arithmetic : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases hlo_200 : l = 0
  · subst hlo_200
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact torsion_point_integrality 0 0 1 Complex.I (fun z => by simp only [exists_adjoin_generator_smul_sq]; ring) (by simp [exists_adjoin_generator_smul_sq])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI complex_cancellation uniform_matrix_estimate_of_arithmetic x y h hT
  by_cases level_ne_one : l = 1
  · subst level_ne_one
    exact torsion_point_integrality 1 1 0 1 (fun z => by simp only [exists_adjoin_generator_smul_sq]; ring) (by simp only [exists_adjoin_generator_smul_sq]; norm_num)
      (by norm_num) one_ne_zero complex_cancellation uniform_matrix_estimate_of_arithmetic complex_cancellation x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (MarkedLabel l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := algebraic_torsion_coordinate l hl hlo_200 level_ne_one (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [MarkedLabel] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + exists_adjoin_generator_smul_sq l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have h_loc_10252 := (mem l).mp hl
    have polynomial_differentiation : exists_adjoin_generator_smul_sq l ∈ algebraicClosure ℚ ℂ := by
      simp only [exists_adjoin_generator_smul_sq]; exact neg_mem (add_mem (one_mem _) h_loc_10252)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem polynomial_differentiation (pow_mem hxA 2))) (mul_mem h_loc_10252 hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end residue_matrix_condition_6.WeierstrassPolynomials_1
