module
public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open ConductorCount_1 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma coefficient_orders_mono {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_loc_2467 : ℕ}
    (hW : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : h_loc_2467 ≤ i₆) : HasCoefficientOrders_1 W j₁ j₂ j₃ j₄ h_loc_2467 :=
  ⟨(pow_dvd_pow _ h₁).trans hW.1, (pow_dvd_pow _ h₂).trans hW.2.1,
    (pow_dvd_pow _ h₃).trans hW.2.2.1, (pow_dvd_pow _ h₄).trans hW.2.2.2.1,
    (pow_dvd_pow _ h₆).trans hW.2.2.2.2⟩

private lemma square_dvd_coordinates (hD : padic_dvd_of_dvd_shifted_product) (hW : HasCoefficientOrders_1 W 1 2 2 3 4)
    {x y : ℤ_[p]} (h : padic_point_condition W x y) : (p : ℤ_[p]) ^ 2 ∣ x ∧ (p : ℤ_[p]) ^ 2 ∣ y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [HasCoefficientOrders_1, padic_point_condition, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩ := hW
  obtain ⟨he, ⟨x', rfl⟩, -⟩ := h
  have hy : (p : ℤ_[p]) ^ (1 + 1) ∣ y :=
    hD p y (p * b₁ * (p * x') + p ^ 2 * b₃) 1 (Dvd.intro (b₁ * x' + b₃) (by ring))
      (Dvd.intro (x' ^ 3 + p * b₂ * x' ^ 2 + p * b₄ * x' + p * b₆) (by linear_combination -he))
  obtain ⟨Y, rfl⟩ := hy
  have hx : x' ^ 3 = p * (Y ^ 2 + b₁ * x' * Y + b₃ * Y - b₂ * x' ^ 2 - b₄ * x' - b₆) :=
    mul_left_cancel₀ (pow_ne_zero 3 PadicInt.prime_p.ne_zero) (by linear_combination -he)
  obtain ⟨x'', rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow (Dvd.intro _ hx.symm)
  exact ⟨Dvd.intro x'' (by ring), dvd_mul_right _ _⟩

private lemma square_dvd_x_cube_dvd_y (hD : padic_dvd_of_dvd_shifted_product)
    (hW : HasCoefficientOrders_1 W 1 2 3 3 5) {x y : ℤ_[p]} (h : padic_point_condition W x y) :
    (p : ℤ_[p]) ^ 2 ∣ x ∧ (p : ℤ_[p]) ^ 3 ∣ y := by
  obtain ⟨⟨X, rfl⟩, -⟩ :=
    square_dvd_coordinates hD (coefficient_orders_mono hW le_rfl le_rfl (by norm_num)
      le_rfl (by norm_num)) h
  refine ⟨dvd_mul_right _ _, ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [HasCoefficientOrders_1, padic_point_condition, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩ := hW
  exact hD p y (p * b₁ * (p ^ 2 * X) + p ^ 3 * b₃) 2 (Dvd.intro (b₁ * X + b₃) (by ring))
    (Dvd.intro (p * X ^ 3 + p * b₂ * X ^ 2 + b₄ * X + b₆) (by linear_combination -h.1))

private lemma reduction_implies_univ_curve_condition (hD : padic_dvd_of_dvd_shifted_product)
    (hW : has_reduction_type W .h_arg_2413) : padic_curve_subset_condition W Set.univ := by
  refine ⟨2, fun x y h _ => ⟨(square_dvd_coordinates hD hW.1 h).1, fun ⟨Z, int_109⟩ => hW.2 ?_⟩⟩
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := square_dvd_coordinates hD hW.1 h
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [has_reduction_type, HasCoefficientOrders_1, padic_point_condition, Affine.equation_iff, pow_one] at hW h int_109
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩, -⟩ := hW
  refine Dvd.intro (p * Z ^ 2 - 4 * p * X ^ 3 - p * b₁ ^ 2 * X ^ 2 - 4 * p * b₂ * X ^ 2 -
    2 * b₁ * b₃ * X - 4 * b₄ * X) ?_
  simp only [WeierstrassCurve.b₆]
  linear_combination 4 * h.1 -
    (2 * (p ^ 2 * Y) + p * b₁ * (p ^ 2 * X) + p ^ 2 * b₃ + p ^ (2 + 1) * Z) * int_109

private lemma reduction_implies_univ_point_condition (hD : padic_dvd_of_dvd_shifted_product)
    (hW : has_reduction_type W .h_arg_3775) : padic_curve_set_condition W Set.univ := by
  intro x₁ y₁ x₂ y₂ h₁ h₂ _ _
  obtain ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩⟩ := square_dvd_x_cube_dvd_y hD hW.1 h₁
  obtain ⟨⟨X₂, rfl⟩, ⟨Y₂, rfl⟩⟩ := square_dvd_x_cube_dvd_y hD hW.1 h₂
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [has_reduction_type, HasCoefficientOrders_1, pow_one] at hW ⊢
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, -⟩, ha⟩ := hW
  refine ⟨3, Dvd.intro (Y₁ + Y₂ + b₁ * X₁ + b₃) (by ring), fun ⟨Z, int_109⟩ => ha ?_⟩
  exact Dvd.intro (Z - X₁ ^ 2 - X₁ * X₂ - X₂ ^ 2 - b₂ * (X₁ + X₂) + b₁ * Y₂)
    (by linear_combination -int_109)

private lemma not_padic_point_condition_of_reduction (hD : padic_dvd_of_dvd_shifted_product)
    (hW : has_reduction_type W .h_arg_14552) {x y : ℤ_[p]} : ¬ padic_point_condition W x y := by
  intro h
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := square_dvd_x_cube_dvd_y hD
    (coefficient_orders_mono hW.1 le_rfl le_rfl le_rfl (by norm_num) le_rfl) h
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [has_reduction_type, HasCoefficientOrders_1, padic_point_condition, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩, ha⟩ := hW
  exact ha (Dvd.intro (Y ^ 2 + b₁ * X * Y + b₃ * Y - X ^ 3 - b₂ * X ^ 2 - b₄ * X)
    (by linear_combination h.1))

theorem padic_reduction_criterion : weierstrass_local_bound_6 := by
  intro hD p _ W
  refine ⟨fun h => ⟨[], [Set.univ], by simp, ?_, fun _ _ _ => Or.inr ⟨Set.univ, by simp⟩, by simp⟩,
    fun h => ⟨[Set.univ], [], ?_, by simp, fun _ _ _ => Or.inl ⟨Set.univ, by simp⟩, by simp⟩,
    fun h => ⟨[], [], by simp, by simp, fun _ _ hc => (not_padic_point_condition_of_reduction hD h hc).elim,
      by simp⟩⟩
  · simpa using reduction_implies_univ_curve_condition hD h
  · simpa using reduction_implies_univ_point_condition hD h

end Corollaries_1
