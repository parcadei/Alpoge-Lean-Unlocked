module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_curve_relation.symm {W W' : WeierstrassCurve ℤ_[p]} (h : padic_curve_relation W W') :
    padic_curve_relation W' W := by
  obtain ⟨r, s, t, rfl⟩ := h
  set C : VariableChange ℤ_[p] := ⟨1, r, s, t⟩
  have hu : C⁻¹.u = 1 := inv_one
  have hC : (⟨1, C⁻¹.r, C⁻¹.s, C⁻¹.t⟩ : VariableChange ℤ_[p]) = C⁻¹ := by rw [← hu]
  exact ⟨C⁻¹.r, C⁻¹.s, C⁻¹.t, by rw [hC, inv_smul_smul]⟩

private theorem padic_curve_relation.discriminant_eq {W W' : WeierstrassCurve ℤ_[p]} (h : padic_curve_relation W W') :
    W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private theorem padic_curve_relation.c_four_eq_of_padic_curve_relation {W W' : WeierstrassCurve ℤ_[p]} (h : padic_curve_relation W W') :
    W'.c₄ = W.c₄ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_c₄]

private theorem HasCoefficientOrders_1.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_loc_2467 : ℕ} (h : HasCoefficientOrders_1 W j₁ j₂ j₃ j₄ h_loc_2467)
    (h₁ : i₁ ≤ j₁ := by omega) (h₂ : i₂ ≤ j₂ := by omega) (h₃ : i₃ ≤ j₃ := by omega)
    (h₄ : i₄ ≤ j₄ := by omega) (h₆ : i₆ ≤ h_loc_2467 := by omega) :
    HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆ :=
  ⟨(pow_dvd_pow _ h₁).trans h.1, (pow_dvd_pow _ h₂).trans h.2.1, (pow_dvd_pow _ h₃).trans h.2.2.1,
    (pow_dvd_pow _ h₄).trans h.2.2.2.1, (pow_dvd_pow _ h₆).trans h.2.2.2.2⟩

private theorem HasCuspAtOrigin_1.galois_prime_set_estimate {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin_1 W) :
    (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨y₂, hb₂⟩⟩ := h
  have h_ne_zero_235 : W.b₄ = p * (2 * x₄ + W.a₁ * x₃) := by rw [b₄, h₃, h₄]; ring
  have h_loc_19943 : W.b₆ = p * (p * x₃ ^ 2 + 4 * x₆) := by rw [b₆, h₃, h₆]; ring
  refine ⟨⟨-p * y₂ ^ 2 * W.b₈ - 8 * p ^ 2 * (2 * x₄ + W.a₁ * x₃) ^ 3 -
      27 * p * (p * x₃ ^ 2 + 4 * x₆) ^ 2 + 9 * p ^ 2 * y₂ * (2 * x₄ + W.a₁ * x₃) *
      (p * x₃ ^ 2 + 4 * x₆), ?_⟩, ⟨p * y₂ ^ 2 - 24 * (2 * x₄ + W.a₁ * x₃), ?_⟩⟩
  · rw [Δ, hb₂, h_ne_zero_235, h_loc_19943]; ring
  · rw [c₄, hb₂, h_ne_zero_235]; ring

private theorem HasCoefficientOrders_1.filtered_independent_frame {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 1 2 2 3) : HasCuspAtOrigin_1 W := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ :=
    HasCoefficientOrders_1.mono (i₁ := 1) (i₂ := 1) (i₃ := 1) (i₄ := 1) (i₆ := 1) h
  rw [pow_one] at h₁ h₂ h₃ h₄ h₆
  exact ⟨h₃, h₄, h₆, dvd_add (dvd_pow h₁ two_ne_zero) (h₂.mul_left 4)⟩

private theorem HasCoefficientOrders_1.prime_cube_dvd_b_eight {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p ^ 2 * x₁ ^ 2 * x₆ + 4 * p * x₂ * x₆ - p ^ 2 * x₁ * x₃ * x₄ + p ^ 2 * x₂ * x₃ ^ 2 -
    p * x₄ ^ 2, ?_⟩
  rw [b₈, h₁, h₂, h₃, h₄, h₆]; ring

private theorem HasCoefficientOrders_1.prime_cube_dvd_b_six {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 3 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders_1.prime_fifth_power_dvd_b_six {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := by
  obtain ⟨-, -, ⟨x₃, h₃⟩, -, ⟨x₆, h₆⟩⟩ := h
  exact ⟨p * x₃ ^ 2 + 4 * x₆, by rw [b₆, h₃, h₆]; ring⟩

private theorem HasCoefficientOrders_1.prime_seventh_power_dvd_cubic_disc {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 1 2 3 4) : (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W := by
  obtain ⟨-, ⟨x₂, h₂⟩, -, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := h
  refine ⟨p * x₂ ^ 2 * x₄ ^ 2 - 4 * p ^ 2 * x₄ ^ 3 - 4 * x₂ ^ 3 * x₆ + 18 * p * x₂ * x₄ * x₆ -
    27 * p * x₆ ^ 2, ?_⟩
  rw [cubicDisc_1, h₂, h₄, h₆]; ring

private def cusp_divisibility_condition (W : WeierstrassCurve ℤ_[p]) : ℕ → Prop
  | 0 => True
  | 1 => HasCuspAtOrigin_1 W
  | 2 => HasCuspAtOrigin_1 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | 3 => HasCuspAtOrigin_1 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | 4 => HasCoefficientOrders_1 W 1 1 2 2 3
  | 5 => HasCoefficientOrders_1 W 1 1 2 3 4
  | 6 => HasCoefficientOrders_1 W 1 2 2 3 4
  | 7 => HasCoefficientOrders_1 W 1 2 3 3 5
  | 8 => HasCoefficientOrders_1 W 1 2 3 4 5
  | _ + 9 => HasCoefficientOrders_1 W 1 2 3 4 6

private theorem cusp_divisibility_condition.curve_stage_of_succ {W : WeierstrassCurve ℤ_[p]} :
    ∀ {i : ℕ}, cusp_divisibility_condition W (i + 1) → cusp_divisibility_condition W i
  | 0, _ => trivial
  | 1, h => h.1
  | 2, h => ⟨h.1, h.2.1⟩
  | 3, h => ⟨HasCoefficientOrders_1.filtered_independent_frame h,
      (pow_dvd_pow _ (by norm_num)).trans (h : HasCoefficientOrders_1 W 1 1 2 2 3).2.2.2.2,
      HasCoefficientOrders_1.prime_cube_dvd_b_eight h⟩
  | 4, h => HasCoefficientOrders_1.mono (j₄ := 3) (h_loc_2467 := 4) h
  | 5, h => HasCoefficientOrders_1.mono (j₂ := 2) (j₃ := 2) h
  | 6, h => HasCoefficientOrders_1.mono (j₃ := 3) (j₄ := 3) (h_loc_2467 := 5) h
  | 7, h => HasCoefficientOrders_1.mono (j₄ := 4) (h_loc_2467 := 5) h
  | 8, h => HasCoefficientOrders_1.mono (h_loc_2467 := 6) h
  | _ + 9, h => h

private theorem cusp_divisibility_condition.mono {W : WeierstrassCurve ℤ_[p]} {i j : ℕ} (h : cusp_divisibility_condition W j)
    (hij : i ≤ j) : cusp_divisibility_condition W i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact h
  | succ k ih => exact ih (cusp_divisibility_condition.curve_stage_of_succ h) (by omega)

private def hom_congruence_of_trace_nondegenerate : SzpiroCase → ℕ
  | .h_arg_4673 _ => 0
  | .h_arg_11857 => 1
  | .h_arg_12436 => 2
  | .h_arg_4618 => 3
  | .h_arg_5960 0 => 4
  | .h_arg_5960 (_ + 1) => 5
  | .h_arg_2413 => 6
  | .h_arg_3775 => 7
  | .h_arg_14552 => 8

private theorem polynomial_cost_le_iterate (κ : SzpiroCase) : hom_congruence_of_trace_nondegenerate κ ≤ 8 := by
  unfold hom_congruence_of_trace_nondegenerate; split <;> omega

private theorem reduction_type_nondegenerate {W : WeierstrassCurve ℤ_[p]} :
    ∀ {κ : SzpiroCase}, has_reduction_type W κ → cusp_divisibility_condition W (hom_congruence_of_trace_nondegenerate κ)
  | .h_arg_4673 _, _ => trivial
  | .h_arg_11857, h => h.1
  | .h_arg_12436, h => ⟨h.1, h.2.1⟩
  | .h_arg_4618, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | .h_arg_5960 0, h => h.1
  | .h_arg_5960 (_ + 1), h => HasCoefficientOrders_1.mono (i₃ := 2) (i₄ := 3) (i₆ := 4) h.1.1
  | .h_arg_2413, h => h.1
  | .h_arg_3775, h => h.1
  | .h_arg_14552, h => h.1

private theorem curve_reduction_case_analysis (hcusp : curve_prime_cusp_condition) (h_loc_16882 : curve_prime_invariant_condition)
    (h_loc_15948 : curve_prime_coefficient_condition) {W W' : WeierstrassCurve ℤ_[p]} (hT : padic_curve_relation W' W) :
    ∀ {κ : SzpiroCase}, has_reduction_type W κ → ¬ cusp_divisibility_condition W' (hom_congruence_of_trace_nondegenerate κ + 1)
  | .h_arg_4673 n, h, h' => by
    obtain ⟨hΔ, hc₄⟩ := HasCuspAtOrigin_1.galois_prime_set_estimate (W := W') h'
    rw [← hT.discriminant_eq] at hΔ
    rw [← hT.c_four_eq_of_padic_curve_relation] at hc₄
    obtain ⟨-, hn, rfl | hn'⟩ := h
    · exact hn (by rwa [zero_add, pow_one])
    · exact hn' hc₄
  | .h_arg_11857, h, h' => h.2 ((hcusp p W' W hT h'.1 h.1).1 h'.2)
  | .h_arg_12436, h, h' => h.2.2 ((hcusp p W' W hT h'.1 h.1).2.1 h'.2.1 h'.2.2)
  | .h_arg_4618, h, h' => by
    obtain ⟨hc, h_ne_zero_923, h_loc_24234⟩ : cusp_divisibility_condition W' 3 := cusp_divisibility_condition.curve_stage_of_succ h'
    exact h.2.2.2 ((hcusp p W' W hT hc h.1).2.2 h_ne_zero_923 h_loc_24234 (HasCoefficientOrders_1.prime_cube_dvd_b_six h'))
  | .h_arg_5960 0, h, h' => h.2 ((h_loc_16882 p W' W hT).1 (HasCoefficientOrders_1.mono h') h.1
      (HasCoefficientOrders_1.prime_seventh_power_dvd_cubic_disc h'))
  | .h_arg_5960 (_ + 1), h, h' => h.1.2 ((h_loc_16882 p W' W hT).2 (HasCoefficientOrders_1.mono h')
      (HasCoefficientOrders_1.mono h.1.1) (h' : HasCoefficientOrders_1 W' 1 2 2 3 4).2.1)
  | .h_arg_2413, h, h' => h.2 ((h_loc_15948 p W' W hT).1 (HasCoefficientOrders_1.mono h') h.1
      (HasCoefficientOrders_1.prime_fifth_power_dvd_b_six h'))
  | .h_arg_3775, h, h' => h.2 ((h_loc_15948 p W' W hT).2.1 (HasCoefficientOrders_1.mono h') h.1
      (h' : HasCoefficientOrders_1 W' 1 2 3 4 5).2.2.2.1)
  | .h_arg_14552, h, h' => h.2 ((h_loc_15948 p W' W hT).2.2 (HasCoefficientOrders_1.mono h') h.1
      (h' : HasCoefficientOrders_1 W' 1 2 3 4 6).2.2.2.2)

private theorem HasStarOrders_1.quadratic_pairing_coefficients {W : WeierstrassCurve ℤ_[p]} {n m : ℕ} (h : HasStarOrders_1 W m)
    (hnm : n < m) : HasStarOrders_1 W n ∧ ¬ SatisfiesStarCondition_1 W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩ := h
  refine ⟨⟨HasCoefficientOrders_1.mono ⟨h₁, h₂, h₃, h₄, h₆⟩, ha₂⟩, ?_⟩
  unfold SatisfiesStarCondition_1
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := hn
    rw [not_not, b₆]
    refine dvd_add ((pow_dvd_pow _ (by omega : 2 * k + 1 + 4 ≤ (m + 4) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega)).trans (h₆.mul_left 4))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h₃ 2
  · rw [not_not]
    refine dvd_sub ((pow_dvd_pow _ (by omega : n + 5 ≤ (m + 5) / 2 * 2)).trans ?_)
      ((pow_dvd_pow _ (by omega : n + 5 ≤ 1 + (m + 3))).trans ?_)
    · rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₄ 2
    · rw [pow_add]
      exact (mul_dvd_mul h₂ h₆).trans ⟨4, by ring⟩

private theorem reduction_type_parameter_unique {W W' : WeierstrassCurve ℤ_[p]} (hT : padic_curve_relation W W') {n m : ℕ}
    (h : has_reduction_type W (.h_arg_4673 n)) (h' : has_reduction_type W' (.h_arg_4673 m)) : n = m := by
  obtain ⟨hn, hn', -⟩ := h
  obtain ⟨hm, hm', -⟩ := h'
  rw [hT.discriminant_eq] at hm hm'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact (hn' ((pow_dvd_pow _ hlt).trans hm)).elim
  · rfl
  · exact (hm' ((pow_dvd_pow _ hlt).trans hn)).elim

private theorem not_lt_of_reduction_types (h_loc_6437 : curve_prime_compatibility) {W W' : WeierstrassCurve ℤ_[p]}
    (hT : padic_curve_relation W W') {n m : ℕ} (h : has_reduction_type W (.h_arg_5960 (n + 1)))
    (h' : has_reduction_type W' (.h_arg_5960 (m + 1))) : ¬ n < m := fun hnm =>
  have h'' := HasStarOrders_1.quadratic_pairing_coefficients h'.1 (n := n + 1) (by omega)
  h''.2 (h_loc_6437 p W W' (n + 1) hT (by omega) h.1 h''.1 h.2)

theorem weierstrass_reduction_uniqueness : reduction_uniqueness_condition := by
  intro hcusp h_loc_16882 h_loc_15948 h_loc_6437 p _ W W' κ hT hW
  have hT' := hT.symm
  refine ⟨fun κ' hW' => ?_, fun h => curve_reduction_case_analysis hcusp h_loc_16882 h_loc_15948 hT' hW
    (cusp_divisibility_condition.mono (j := 9) h (by have := polynomial_cost_le_iterate κ; omega))⟩
  rcases lt_trichotomy (hom_congruence_of_trace_nondegenerate κ) (hom_congruence_of_trace_nondegenerate κ') with hlt | heq | hlt
  · exact (curve_reduction_case_analysis hcusp h_loc_16882 h_loc_15948 hT' hW
      (cusp_divisibility_condition.mono (reduction_type_nondegenerate hW') hlt)).elim
  · rcases κ with n | _ | _ | _ | (_ | n) | _ | _ | _ <;>
      rcases κ' with m | _ | _ | _ | (_ | m) | _ | _ | _ <;>
      simp only [hom_congruence_of_trace_nondegenerate] at heq <;> first | rfl | omega | skip
    · rw [reduction_type_parameter_unique hT hW hW']
    · rw [le_antisymm (not_lt.1 (not_lt_of_reduction_types h_loc_6437 hT' hW' hW))
        (not_lt.1 (not_lt_of_reduction_types h_loc_6437 hT hW hW'))]
  · exact (curve_reduction_case_analysis hcusp h_loc_16882 h_loc_15948 hT hW'
      (cusp_divisibility_condition.mono (reduction_type_nondegenerate hW) hlt)).elim

end Corollaries_1.ConductorCount_1
