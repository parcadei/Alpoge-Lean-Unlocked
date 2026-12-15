module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma second_period_ne_zero_1 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma mem_normalized_lattice_iff {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) {z : ℂ} :
    z ∈ (period_pair_of_tau τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := second_period_ne_zero_1 Λ
  simp only [PeriodPair.mem_lattice, period_pair_of_tau, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private noncomputable def normalized_lattice_equiv {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.lattice ≃ (period_pair_of_tau τ).lattice where
  toFun l := ⟨l / Λ.ω₂, (mem_normalized_lattice_iff hτ).2 <| by
    rw [mul_div_cancel₀ _ (second_period_ne_zero_1 Λ)]; exact l.2⟩
  invFun l := ⟨Λ.ω₂ * l, (mem_normalized_lattice_iff hτ).1 l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ (second_period_ne_zero_1 Λ)
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ (second_period_ne_zero_1 Λ)

private lemma normalized_eisenstein_sum {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (n : ℕ) :
    (period_pair_of_tau τ).G n = Λ.ω₂ ^ n * Λ.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (normalized_lattice_equiv hτ).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / Λ.ω₂ : ℂ) ^ n)⁻¹ = Λ.ω₂ ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma weierstrass_p_normalized {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    (period_pair_of_tau τ).weierstrassP z = Λ.ω₂ ^ 2 * Λ.weierstrassP (Λ.ω₂ * z) := by
  have hc := second_period_ne_zero_1 Λ
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (normalized_lattice_equiv hτ).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (z - (l : ℂ) / Λ.ω₂) ^ 2 - 1 / ((l : ℂ) / Λ.ω₂) ^ 2 =
    Λ.ω₂ ^ 2 * (1 / (Λ.ω₂ * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show z - (l : ℂ) / Λ.ω₂ = (Λ.ω₂ * z - l) / Λ.ω₂ by
    rw [sub_div, mul_div_cancel_left₀ _ hc]]
  simp only [div_pow, one_div_div]
  ring

noncomputable def torsion_point_coordinate {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (k : Fin 3) (a : Fin 2 → ZMod p) : L :=
  match k with
  | 0 => algebraMap F L W.c₄ * algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) /
      algebraMap F L W.Δ
  | 1 => algebraMap F L W.c₄ ^ 2 * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 / algebraMap F L W.Δ
  | 2 => algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 / algebraMap F L W.Δ

theorem map_torsion_coordinate_1 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : WeierstrassLevelStructure F L W p ι ζ) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ι (torsion_point_coordinate P.e k a) = modular_torsion_coordinate k p a P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := second_period_ne_zero_1 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.g₂, WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [PeriodPair.g₃, WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have h_loc_13704 : upper_half_plane_function P.τ = Λ.ω₂ ^ 4 * ι (algebraMap F L W.c₄) := by
    rw [upper_half_plane_function, PeriodPair.g₂, normalized_eisenstein_sum hτ]
    linear_combination (12 * Λ.ω₂ ^ 4) * hg₂
  have h_loc_16794 : upper_half_plane_function_1 P.τ = Λ.ω₂ ^ 6 * ι (algebraMap F L W.c₆) := by
    rw [upper_half_plane_function_1, PeriodPair.g₃, normalized_eisenstein_sum hτ]
    linear_combination (216 * Λ.ω₂ ^ 6) * hg₃
  have h_loc_21985 : upper_half_plane_value P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [upper_half_plane_value, h_loc_13704, h_loc_16794]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : modular_torsion_value p a P.τ =
      Λ.ω₂ ^ 2 * (ι ((P.e a).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    rw [modular_torsion_value, weierstrass_p_normalized hτ, hx a ha, scaled_period_vector]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  fin_cases k <;>
    simp only [torsion_point_coordinate, modular_torsion_coordinate, map_div₀, map_mul, map_add, map_pow, map_ofNat, h_loc_13704,
      h_loc_16794, h_loc_21985, hX] <;>
    field_simp

end Corollaries_1
