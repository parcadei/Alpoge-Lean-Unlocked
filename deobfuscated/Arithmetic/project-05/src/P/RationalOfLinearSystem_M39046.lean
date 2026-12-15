module
public import P.WeightedHeightInequalityWithError_M16860

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open w_arith.V.EffectiveForm_1 IntegralPolynomialModules

private theorem rational_of_linear_system {x y : ℝ} {a b c d e f : ℚ} (dif_105 : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast dif_105
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem rational_coordinates_of_rational_distances {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨inu_100, hi⟩ := h i
  obtain ⟨affine_row_derivative, hj⟩ := h j
  obtain ⟨integer_matrix_certificate_spec, hk⟩ := h k
  refine rational_of_linear_system (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := inu_100 ^ 2 - affine_row_derivative ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := inu_100 ^ 2 - integer_matrix_certificate_spec ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem exceptional_rat_cast_real {e : ℕ} {x y : ℚ} (h : Exceptional_1 e ![x, y]) :
    Exceptional_1 e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have wed_100 : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [wed_100, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def rational_plane_points : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem exceptional_point_family_bound : number_field_finite_set_hypothesis := by
  intro B hB
  have hR : uniform_planar_bound B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := rational_coordinates_of_rational_distances hc h
    refine exceptional_rat_cast_real (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 rational_plane_points ?_ ⟨0, 1, 2, by simp [rational_plane_points]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [rational_plane_points]
  · intro i
    fin_cases i <;> simp [rational_plane_points, rational_parameter_condition]
  · fin_cases i <;> simpa [rational_plane_points]

end Corollaries_1.NumberFieldPolynomials_4
