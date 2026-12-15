module
public import P.ExistsGluedResidueData_M28044
public import P.SummableNormThetaTerms_M76365

@[expose] public section

noncomputable section

namespace Corollaries_1.zilber_pink_conjecture_1
open Complex Real DedekindDifferential

theorem analytic_differential_condition_61 : exists_lattice_theta_function := by
  intro Λ
  have hind := LinearIndependent.pair_iff.mp Λ.indep
  have h1 : Λ.ω₁ ≠ 0 := by
    intro h
    have := hind 1 0 (by simp [h])
    norm_num at this
  have has_fderiv_at_im_of_has_deriv_at : (Λ.ω₂ / Λ.ω₁).im ≠ 0 := by
    intro h
    have hr : (((Λ.ω₂ / Λ.ω₁).re : ℝ) : ℂ) = Λ.ω₂ / Λ.ω₁ := Complex.ext (by simp) (by simp [h])
    have := hind (Λ.ω₂ / Λ.ω₁).re (-1) (by
      rw [Complex.real_smul, hr, neg_one_smul, div_mul_cancel₀ _ h1, add_neg_cancel])
    norm_num at this
  obtain ⟨ε, hε, hτ⟩ : ∃ ε : ℤ, (ε : ℂ) * ε = 1 ∧ 0 < ((ε : ℂ) * (Λ.ω₂ / Λ.ω₁)).im := by
    rcases lt_or_gt_of_ne has_fderiv_at_im_of_has_deriv_at with h | h
    · exact ⟨-1, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  set τ := (ε : ℂ) * (Λ.ω₂ / Λ.ω₁) with h_arg_5288
  have h_loc_18213 : ∀ m n : ℤ, Λ.basis.coord 1 (m * Λ.ω₁ + n * Λ.ω₂) = n := by
    intro m n
    rw [show (m : ℂ) * Λ.ω₁ + n * Λ.ω₂ = (m : ℝ) • Λ.basis 0 + (n : ℝ) • Λ.basis 1 by
      simp [Complex.real_smul], map_add, map_smul, map_smul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  have h_ne_zero_831 : ∀ n : ℤ, ((ε * n : ℤ) : ℂ) * τ = n * (Λ.ω₂ / Λ.ω₁) := by
    intro n
    rw [h_arg_5288]
    push_cast
    linear_combination ((n : ℂ) * (Λ.ω₂ / Λ.ω₁)) * hε
  have height_ratio_le : ∀ m n : ℤ, ((m : ℂ) * Λ.ω₁ + n * Λ.ω₂) / Λ.ω₁ = m + ((ε * n : ℤ) : ℂ) * τ := by
    intro m n
    rw [h_ne_zero_831]
    field_simp
  let η : ℂ →ₗ[ℝ] ℂ := (Λ.basis.coord 1).smulRight (-2 * π * I * ε / Λ.ω₁)
  have hη : ∀ m n : ℤ, η (m * Λ.ω₁ + n * Λ.ω₂) = -2 * π * I * ε * n / Λ.ω₁ := by
    intro m n
    simp only [η, LinearMap.smulRight_apply, h_loc_18213, Complex.real_smul]
    push_cast
    ring
  let θ : ℂ → ℂ := fun z => iterated_measure_bound τ (z / Λ.ω₁)
  have h_loc_11455 : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * cexp (η ω * (z + ω / 2)) * θ z := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨(m + ε * n + m * (ε * n)).negOnePow, fun z => ?_⟩
    simp only [θ]
    rw [add_div, height_ratio_le, theta_quasiperiodicity hτ, hη]
    congr 2
    rw [h_ne_zero_831]
    push_cast
    field_simp
  have house_zero_2 : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice := by
    intro z
    simp only [θ]
    rw [theta_eq_zero_iff_1 hτ, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, k, hk⟩
      refine ⟨m, ε * k, ?_⟩
      rw [div_eq_iff h1] at hk
      rw [hk, h_arg_5288]
      push_cast
      field_simp
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, ε * n, height_ratio_le m n⟩
  have hdiff : Differentiable ℂ θ := (differentiable_iterated_measure_bound hτ).comp (by fun_prop)
  have has_matrix_derivative_at_ratio : deriv θ 0 ≠ 0 := by
    have combine_arithmetic_bounds : HasDerivAt (fun z : ℂ => z / Λ.ω₁) (1 / Λ.ω₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).div_const Λ.ω₁
    have hout : HasDerivAt (iterated_measure_bound τ) (deriv (iterated_measure_bound τ) 0) (0 / Λ.ω₁) := by
      rw [zero_div]
      exact (differentiable_iterated_measure_bound hτ 0).hasDerivAt
    show deriv (iterated_measure_bound τ ∘ fun z => z / Λ.ω₁) 0 ≠ 0
    rw [(hout.comp 0 combine_arithmetic_bounds).deriv]
    exact mul_ne_zero (theta_deriv_zero_ne_zero hτ) (one_div_ne_zero h1)
  refine ⟨η, θ, hdiff, house_zero_2, fun z hz => ?_, h_loc_11455⟩
  obtain ⟨s, hs⟩ := h_loc_11455 z hz
  have h_ne_zero_1249 : θ 0 = 0 := (house_zero_2 0).mpr (zero_mem _)
  have hR : HasDerivAt (fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w)
      (((s : ℤ) : ℂ) * (cexp (η z * (0 + z / 2)) * (η z * 1)) * θ 0 +
        ((s : ℤ) : ℂ) * cexp (η z * (0 + z / 2)) * deriv θ 0) 0 := by
    have he : HasDerivAt (fun w => η z * (w + z / 2)) (η z * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).add_const (z / 2)).const_mul (η z)
    exact (he.cexp.const_mul ((s : ℤ) : ℂ)).fun_mul (hdiff 0).hasDerivAt
  have hL : deriv (fun w => θ (w + z)) 0 = deriv θ z := by
    rw [deriv_comp_add_const, zero_add]
  rw [← hL, show (fun w => θ (w + z)) = fun w => ((s : ℤ) : ℂ) * cexp (η z * (w + z / 2)) * θ w from funext hs,
    hR.deriv, h_ne_zero_1249, mul_zero, zero_add]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) has_matrix_derivative_at_ratio
  norm_cast
  exact s.ne_zero

end Corollaries_1.zilber_pink_conjecture_1
