import P.ExistsCommonNumberField_M50809

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem analytic_interpolation_of_height_bound (cl : Bou_101) (cusp_norm_bounds : differential_extension_condition_5) (fa : witt_homogeneous_certificate) {g k : ℕ} (d : ℕ) {C : ℂ → FixedPairDecomposition ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (wed_100 : ∀ s ∈ ball (0 : ℂ) r, (C s).card_mul_error_le = (C 0).card_mul_error_le ∧ (C s).theta_value_entry_nonvanishing) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : GaloisEquivariantPlaneData k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → QuadraticAlgebraPresentation φ f u → ∀ T, (u.F T).Separable →
            sum_100 φ h' T = (monic_of_monic_specializations u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ homogeneous_system_of_integral_extension φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, h_loc_2478, hmf, hh, is_unit_of_matrix_base_change, house_zero_2⟩ := exists_common_number_field cl fa hr hd wed_100 hk a h
  obtain ⟨c, -, hc⟩ := cusp_norm_bounds g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf h_loc_2478 hmf hh
  obtain ⟨eventual_transform_set, h_mem_1697, h_arg_8860⟩ := exists_analytic_polynomial_evaluation I
  obtain ⟨extend_local_section_2, hGE, h_arg_7839⟩ := exists_analytic_polynomial_evaluation E
  choose GP h_loc_7162 h_mem_1006 using fun i j => exists_analytic_polynomial_evaluation (P i j)
  refine ⟨fun z => c * eventual_transform_set z, extend_local_section_2, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (eval_section_at_point ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (h_mem_1697 z hz), hGE z hz, fun i j => h_loc_7162 i j z hz⟩,
    fun i => (dite_eq_left hr).trans (house_zero_2 i), fun s hs => ?_⟩
  obtain ⟨hC, h_surj_15, pairing_sub_left⟩ := is_unit_of_matrix_base_change ⟨s, hs⟩
  have hIs := hI (eval_section_at_point ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (eval_section_at_point ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [h_arg_8860 ⟨s, hs⟩, h_arg_7839 ⟨s, hs⟩, fun i j => h_mem_1006 i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans h_surj_15.symm) (e₂.trans pairing_sub_left.symm) e₃ hu T hT

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
