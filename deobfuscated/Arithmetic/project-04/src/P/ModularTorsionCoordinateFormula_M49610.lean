module
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

noncomputable def torsion_representative (p : ℕ) (Λ : PeriodPair) (v : Fin 2 → ZMod p) : ℂ :=
  (((v 0).val : ℂ) * Λ.ω₂ - ((v 1).val : ℂ) * Λ.ω₁) / p

private noncomputable def weierstrass_point_equiv (L L' : PeriodPair) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨a * l, (h _).2 (by rw [inv_mul_cancel_left₀ ha]; exact l.2)⟩
  invFun l := ⟨a⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ ha _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ ha _)

private lemma eisenstein_of_scaled_lattice {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (n : ℕ) :
    L'.G n = (a ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (weierstrass_point_equiv L L' ha h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((a * l : ℂ) ^ n)⁻¹ = (a ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_p_lattice_scaling {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (a * z) = (a ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (weierstrass_point_equiv L L' ha h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (a * z - a * l) ^ 2 - 1 / (a * l) ^ 2 = (a ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma second_period_ne_zero_6 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.1 Λ.indep 0 1 (by simp [h])
  exact one_ne_zero this.2

private lemma mem_lattice_iff_normalized {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (z : ℂ) : z ∈ Λ.lattice ↔ Λ.ω₂⁻¹ * z ∈ (period_pair_of_tau τ).lattice := by
  have ha := second_period_ne_zero_6 Λ
  have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
  simp only [PeriodPair.mem_lattice, period_pair_of_tau, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hω]
    field_simp
    ring
  · rintro ⟨m, n, hmn⟩
    refine ⟨n, m, ?_⟩
    rw [hω, ← mul_inv_cancel_left₀ ha z, ← hmn]
    ring

private lemma invariants_of_period_ratio {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.g₂ = (Λ.ω₂ ^ 4)⁻¹ * (period_pair_of_tau τ).g₂ ∧ Λ.g₃ = (Λ.ω₂ ^ 6)⁻¹ * (period_pair_of_tau τ).g₃ := by
  have ha := second_period_ne_zero_6 Λ
  have h := mem_lattice_iff_normalized hτ
  constructor
  · rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_of_scaled_lattice ha h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_of_scaled_lattice ha h]
    ring

private lemma div_eq_of_common_twelfth_power {X Y X' Y' c : ℂ} (hc : c ≠ 0) (hX : X' = c * X)
    (hY : Y' = c * Y) : X / Y = X' / Y' := by
  rw [hX, hY, mul_div_mul_left _ _ hc]

theorem modular_torsion_coordinate_formula (p : ℕ) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (v : Fin 2 → ZMod p) :
    modular_torsion_coordinate 0 p v τ = 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP (torsion_representative p Λ v) /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      modular_torsion_coordinate 1 p v τ = (12 * Λ.g₂) ^ 2 * Λ.weierstrassP (torsion_representative p Λ v) ^ 2 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      modular_torsion_coordinate 2 p v τ = 216 * Λ.g₃ * Λ.weierstrassP (torsion_representative p Λ v) ^ 3 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have ha := second_period_ne_zero_6 Λ
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  obtain ⟨h₂, h₃⟩ := invariants_of_period_ratio hτ
  have hx : Λ.weierstrassP (torsion_representative p Λ v) = (Λ.ω₂ ^ 2)⁻¹ * modular_torsion_value p v τ := by
    have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
    have hP : torsion_representative p Λ v = Λ.ω₂ * scaled_period_vector p v τ := by
      rw [torsion_representative, scaled_period_vector, hω]
      ring
    rw [hP, weierstrass_p_lattice_scaling ha (mem_lattice_iff_normalized hτ)]
    rfl
  rw [h₂, h₃, hx]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine div_eq_of_common_twelfth_power hc ?_ ?_ <;>
    simp only [upper_half_plane_value, upper_half_plane_function, upper_half_plane_function_1] <;>
    ring

theorem modular_discriminant_eq_invariant_ratio (blo_104 : modular_value_eq_discriminant) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    modular_discriminant τ = (12 * Λ.g₂) ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (second_period_ne_zero_6 Λ))
  obtain ⟨h₂, h₃⟩ := invariants_of_period_ratio hτ
  rw [← blo_104 τ, modular_value_1, upper_half_plane_value, upper_half_plane_function, upper_half_plane_function_1, h₂, h₃]
  refine div_eq_of_common_twelfth_power hc ?_ ?_ <;> ring

end Corollaries_1
