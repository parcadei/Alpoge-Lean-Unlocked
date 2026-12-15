module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private noncomputable def lattice_scaling_equiv (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma lattice_eisenstein_sum_scale (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (lattice_scaling_equiv L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [lattice_scaling_equiv, mul_pow]
  ring

private lemma mem_normalized_lattice_iff (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (period_pair_of_tau τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, period_pair_of_tau, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring


theorem modular_discriminant_eq_j_inv (blo_104 : modular_value_eq_discriminant) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0)
    (Λ : PeriodPair) (hΛ : is_period_pair W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    modular_discriminant τ = jInv_1 W := by
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := mem_normalized_lattice_iff Λ τ hτ hω
  have h4 := lattice_eisenstein_sum_scale Λ (period_pair_of_tau τ) Λ.ω₂ hω h 4
  have abv_100 := lattice_eisenstein_sum_scale Λ (period_pair_of_tau τ) Λ.ω₂ hω h 6
  obtain ⟨h2, h3⟩ := hΛ
  have hlo_110 : W.c₄ = (Λ.ω₂ ^ 4)⁻¹ * upper_half_plane_function τ := by
    have e : W.c₄ = 12 * Λ.g₂ := by rw [h2]; ring
    rw [e, PeriodPair.g₂, h4, upper_half_plane_function, PeriodPair.g₂]
    ring
  have h_loc_21023 : W.c₆ = (Λ.ω₂ ^ 6)⁻¹ * upper_half_plane_function_1 τ := by
    have e : W.c₆ = 216 * Λ.g₃ := by rw [h3]; ring
    rw [e, PeriodPair.g₃, abv_100, upper_half_plane_function_1, PeriodPair.g₃]
    ring
  have hD : W.Δ = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * upper_half_plane_value τ := by
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [W.c_relation, hlo_110, h_loc_21023, upper_half_plane_value]
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  rw [← blo_104 τ, modular_value_1, jInv_1, hD, hlo_110, mul_pow, mul_div_mul_left _ _ hk]

end Corollaries_1
