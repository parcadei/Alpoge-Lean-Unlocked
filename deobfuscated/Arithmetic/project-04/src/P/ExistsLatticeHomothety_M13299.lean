module
public import P.MatrixFactor_M98314
public import P.ExistsScaledPeriodPair_M58944
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.ModularPolynomialConditionHolds_M39187

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma exists_weighted_scale {x₁ y₁ x₂ y₂ : ℂ} (h₁ : x₁ ^ 3 - y₁ ^ 2 ≠ 0)
    (h₂ : x₂ ^ 3 - y₂ ^ 2 ≠ 0) (key : x₁ ^ 3 * y₂ ^ 2 = x₂ ^ 3 * y₁ ^ 2) :
    ∃ μ : ℂ, μ ≠ 0 ∧ x₂ = μ ^ 4 * x₁ ∧ y₂ = μ ^ 6 * y₁ := by
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hy₁ : y₁ ≠ 0 := by rintro rfl; simp at h₁
    have hx₂ : x₂ = 0 := by
      have h0 : x₂ ^ 3 * y₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hy₁] using h0
    subst hx₂
    have hy₂ : y₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y₂ / y₁) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hy₂ (by simpa [hy₁, eq_comm] using hμ)
    exact ⟨μ, hμ0, by ring, by rw [hμ]; field_simp⟩
  by_cases hy₁ : y₁ = 0
  · subst hy₁
    have hy₂ : y₂ = 0 := by
      have h0 : x₁ ^ 3 * y₂ ^ 2 = 0 := by rw [key]; ring
      simpa [hx₁] using h0
    subst hy₂
    have hx₂ : x₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (x₂ / x₁) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hx₂ (by simpa [hx₁, eq_comm] using hμ)
    exact ⟨μ, hμ0, by rw [hμ]; field_simp, by ring⟩
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl
    have hx₂ : x₂ = 0 := by
      have h0 : x₂ ^ 3 * y₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hy₁] using h0
    subst hx₂
    simp at h₂
  have hx₂ : x₂ ≠ 0 := by
    rintro rfl
    have h0 : x₁ ^ 3 * y₂ ^ 2 = 0 := by rw [key]; ring
    simp [hx₁, hy₂] at h0
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y₂ * x₁ / (y₁ * x₂)) (by norm_num : 0 < 2)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h0 : y₂ * x₁ / (y₁ * x₂) = 0 := by simpa [eq_comm] using hμ
    simp [hx₁, hx₂, hy₁, hy₂] at h0
  have h4 : μ ^ 4 = x₂ / x₁ := by
    rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ]
    field_simp
    linear_combination key
  refine ⟨μ, hμ0, by rw [h4]; field_simp, ?_⟩
  rw [show μ ^ 6 = μ ^ 2 * μ ^ 4 by ring, hμ, h4]
  field_simp

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem exists_lattice_homothety (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a : F →+* L) :
    ∃ (Λ : PeriodPair) (c : ℂ), is_period_pair (W.map (f.ι.comp a)) Λ ∧ c ≠ 0 ∧
      ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_of_tau (f.τ a)).lattice, z = c * ω := by
  have h_le_6540 : (W.map (f.ι.comp a)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hj : modular_discriminant (f.τ a) = (W.map (f.ι.comp a)).c₄ ^ 3 / (W.map (f.ι.comp a)).Δ := by
    rw [← f.invariant a, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
    simp [map_div₀, map_pow]
  have h_le_6526 : upper_half_plane_function (f.τ a) ^ 3 - upper_half_plane_function_1 (f.τ a) ^ 2 ≠ 0 := by
    intro h0
    apply upper_half_plane_value_ne_zero_1 (f.τ a)
    rw [upper_half_plane_value, h0, zero_div]
  have h_loc_679 : (W.map (f.ι.comp a)).c₄ ^ 3 - (W.map (f.ι.comp a)).c₆ ^ 2 ≠ 0 := by
    rw [← (W.map (f.ι.comp a)).c_relation]
    exact mul_ne_zero (by norm_num) h_le_6540
  have key : upper_half_plane_function (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c₆ ^ 2 =
      (W.map (f.ι.comp a)).c₄ ^ 3 * upper_half_plane_function_1 (f.τ a) ^ 2 := by
    have h := hj
    rw [← modular_polynomial_condition_holds (f.τ a), modular_value_1, div_eq_div_iff (upper_half_plane_value_ne_zero_1 _) h_le_6540,
      upper_half_plane_value] at h
    linear_combination -1728 * h + upper_half_plane_function (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c_relation
  obtain ⟨μ, hμ, h4, abv_100⟩ := exists_weighted_scale h_le_6526 h_loc_679 key
  obtain ⟨Λ, hmem, hg₂, hg₃, -⟩ := exists_scaled_period_pair (period_pair_of_tau (f.τ a)) hμ
  refine ⟨Λ, μ⁻¹, ⟨?_, ?_⟩, inv_ne_zero hμ, fun z => ?_⟩
  · rw [hg₂, h4, upper_half_plane_function]
    ring
  · rw [hg₃, abv_100, upper_half_plane_function_1]
    ring
  · rw [hmem]
    constructor
    · intro hz
      exact ⟨μ * z, hz, by rw [inv_mul_cancel_left₀ hμ]⟩
    · rintro ⟨ω, hω, rfl⟩
      rwa [mul_inv_cancel_left₀ hμ]

theorem lattice_endomorphism_is_integer (f : Frame W p L) (hΔ : W.Δ ≠ 0) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) (a : F →+* L)
    {α : ℂ} (hα : ∀ ω ∈ (period_pair_of_tau (f.τ a)).lattice, α * ω ∈ (period_pair_of_tau (f.τ a)).lattice) :
    ∃ n : ℤ, α = n := by
  obtain ⟨Λ, c, hΛ, -, hmem⟩ := exists_lattice_homothety f hΔ a
  refine commute_adjoin_of_commute_pow (f.ι.comp a) Λ hΛ α fun z hz => ?_
  obtain ⟨ω, hω, rfl⟩ := (hmem z).1 hz
  exact (hmem _).2 ⟨α * ω, hα ω hω, by ring⟩

theorem frame_j_nonexceptional (f : Frame W p L) (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728) (a : F →+* L) :
    modular_discriminant (f.τ a) ≠ 0 ∧ modular_discriminant (f.τ a) ≠ 1728 := by
  have he : modular_discriminant (f.τ a) = (f.ι.comp a) (jInv_1 W) := (f.invariant a).symm
  rw [he]
  refine ⟨fun h => hj ((f.ι.comp a).injective (by rw [h, map_zero])),
    fun h => hj' ((f.ι.comp a).injective (by rw [h, map_ofNat]))⟩

end Corollaries_1.SubspaceDegree
