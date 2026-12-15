module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma period_pair_first (τ : ℍ) : (period_pair_of_tau τ).ω₁ = 1 := rfl

private lemma period_pair_second (τ : ℍ) : (period_pair_of_tau τ).ω₂ = τ := rfl

private lemma mul_mem_lattice {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma eisenstein_sum_unit_invariant {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def distinguished_half_plane_point : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma elliptic_point_coe : (distinguished_half_plane_point : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma rho_sq_eq_neg_one_sub_rho : (distinguished_half_plane_point : ℂ) ^ 2 = -1 - distinguished_half_plane_point := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [elliptic_point_coe, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [elliptic_point_coe, pow_two]
    ring

private lemma rho_mul_mem_lattice :
    ∀ ω ∈ (period_pair_of_tau distinguished_half_plane_point).lattice,
      (distinguished_half_plane_point : ℂ) * ω ∈ (period_pair_of_tau distinguished_half_plane_point).lattice := fun _ hω =>
  mul_mem_lattice
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [period_pair_first, period_pair_second]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [period_pair_first, period_pair_second]; push_cast
      linear_combination (-1 : ℂ) * rho_sq_eq_neg_one_sub_rho⟩) hω

private lemma eisenstein_four_eq_zero_at_rho : (period_pair_of_tau distinguished_half_plane_point).G 4 = 0 := by
  set ρ : ℂ := (distinguished_half_plane_point : ℂ) with h_loc_19799
  have hρ : ρ ^ 2 = -1 - ρ := rho_sq_eq_neg_one_sub_rho
  have hβ : ∀ ω ∈ (period_pair_of_tau distinguished_half_plane_point).lattice,
      (-1 - ρ) * ω ∈ (period_pair_of_tau distinguished_half_plane_point).lattice := fun _ hω =>
    mul_mem_lattice
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [period_pair_first, period_pair_second]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [period_pair_first, period_pair_second]; push_cast
        linear_combination hρ⟩) hω
  have h := eisenstein_sum_unit_invariant (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    rho_mul_mem_lattice hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ distinguished_half_plane_point.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
    simp [h_loc_19799, elliptic_point_coe] at has_fderiv_at_im_of_has_deriv_at
  have h2 : (ρ - 1) * (period_pair_of_tau distinguished_half_plane_point).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (period_pair_of_tau distinguished_half_plane_point).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma imaginary_unit_mul_mem_lattice :
    ∀ ω ∈ (period_pair_of_tau UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (period_pair_of_tau UpperHalfPlane.I).lattice := fun _ hω =>
  mul_mem_lattice
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [period_pair_first, period_pair_second]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [period_pair_first, period_pair_second]⟩) hω

private lemma eisenstein_six_eq_zero_at_i : (period_pair_of_tau UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (period_pair_of_tau UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (period_pair_of_tau UpperHalfPlane.I).lattice := fun _ hω =>
    mul_mem_lattice
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [period_pair_first, period_pair_second]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [period_pair_first, period_pair_second]⟩) hω
  have h := eisenstein_sum_unit_invariant (α := Complex.I) (by simp) imaginary_unit_mul_mem_lattice hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (period_pair_of_tau UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma modular_denominator_ne_zero (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have dif_105 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
  have twisted_real_part_cosine_bound := congrArg Complex.re h0
  simp [τ.im_ne_zero] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  simp [has_fderiv_at_im_of_has_deriv_at] at twisted_real_part_cosine_bound
  rw [has_fderiv_at_im_of_has_deriv_at, twisted_real_part_cosine_bound] at dif_105
  simp at dif_105

private lemma coe_modular_smul (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma mem_lattice_smul_iff (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (period_pair_of_tau (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (period_pair_of_tau τ).lattice := by
  have dif_105 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := modular_denominator_ne_zero g τ
  have h_mem_1895 := coe_modular_smul g τ
  simp only [PeriodPair.mem_lattice, period_pair_first, period_pair_second, h_mem_1895]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * dif_105

private lemma smul_rho_ne_i (g : SL(2, ℤ)) : g • distinguished_half_plane_point ≠ UpperHalfPlane.I := by
  intro hg
  have dif_105 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [coe_modular_smul, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (modular_denominator_ne_zero g distinguished_half_plane_point)] at h
  have twisted_real_part_cosine_bound := congrArg Complex.re h
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp [elliptic_point_coe] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at dif_105
  simp at dif_105

private lemma modular_invariant_rho_eq_zero (blo_104 : modular_value_eq_discriminant) : modular_discriminant distinguished_half_plane_point = 0 := by
  rw [← blo_104, modular_value_1, upper_half_plane_function, PeriodPair.g₂, eisenstein_four_eq_zero_at_rho]
  simp

private lemma modular_discriminant_at_i (hF : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant) : modular_discriminant UpperHalfPlane.I = 1728 := by
  have h_loc_21644 : upper_half_plane_function_1 UpperHalfPlane.I = 0 := by
    rw [upper_half_plane_function_1, PeriodPair.g₃, eisenstein_six_eq_zero_at_i]
    simp
  by_cases hc₄ : upper_half_plane_function UpperHalfPlane.I = 0
  · exfalso
    have h0 : modular_discriminant distinguished_half_plane_point = modular_discriminant UpperHalfPlane.I := by
      rw [modular_invariant_rho_eq_zero blo_104, ← blo_104, modular_value_1, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 distinguished_half_plane_point UpperHalfPlane.I).1 h0
    exact smul_rho_ne_i g hg
  · rw [← blo_104, modular_value_1, upper_half_plane_value, h_loc_21644]
    field_simp
    ring

theorem exists_nonintegral_lattice_endomorphism (hF : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant) (τ : ℍ)
    (hj : modular_discriminant τ = 0 ∨ modular_discriminant τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (period_pair_of_tau τ).lattice, α * ω ∈ (period_pair_of_tau τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, h_loc_6163, hα, h_le_4205⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, modular_discriminant τ₀ = modular_discriminant τ ∧
      (∀ ω ∈ (period_pair_of_tau τ₀).lattice, α * ω ∈ (period_pair_of_tau τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨distinguished_half_plane_point, distinguished_half_plane_point, by rw [modular_invariant_rho_eq_zero blo_104, h],
        rho_mul_mem_lattice, fun n hn => ?_⟩
      have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hn
      simp [elliptic_point_coe] at has_fderiv_at_im_of_has_deriv_at
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [modular_discriminant_at_i hF blo_104, h], imaginary_unit_mul_mem_lattice, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 h_loc_6163
  refine ⟨α, fun ω hω => ?_, h_le_4205⟩
  rw [mem_lattice_smul_iff] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end Corollaries_1
