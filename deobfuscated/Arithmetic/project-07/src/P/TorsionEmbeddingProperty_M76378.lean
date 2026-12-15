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

private lemma weierstrass_p_scaled_lattice (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (c * z) = (c ^ 2)⁻¹ * M.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (lattice_scaling_equiv L M c hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1 with l
  change 1 / (c * z - c * (l : ℂ)) ^ 2 - 1 / (c * (l : ℂ)) ^ 2 =
    (c ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv]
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

open Classical in
noncomputable def weierstrass_point_coordinate {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (P : (W.baseChange L).toAffine.Point) : L :=
  let x := P.xRep 0 + algebraMap K L W.b₂ / 12
  (valuation_exponent_1 k p : L) * match k with
  | 0 => algebraMap K L W.c₄ * algebraMap K L W.c₆ * x / algebraMap K L W.Δ
  | 1 => algebraMap K L W.c₄ ^ 2 * x ^ 2 / algebraMap K L W.Δ
  | 2 => algebraMap K L W.c₆ * x ^ 3 / algebraMap K L W.Δ

open Classical in
theorem torsion_embedding_property {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (hΔ : W.Δ ≠ 0) (k : Fin 3) (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0) :
    ι (weierstrass_point_coordinate k p W (e v)) = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ := by
  obtain ⟨Λ, ⟨h2, h3⟩, hτ', hx⟩ := hτ
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := mem_normalized_lattice_iff Λ τ hτ' hω
  have h4 := lattice_eisenstein_sum_scale Λ (period_pair_of_tau τ) Λ.ω₂ hω h 4
  have abv_100 := lattice_eisenstein_sum_scale Λ (period_pair_of_tau τ) Λ.ω₂ hω h 6
  have hlo_110 : ι (algebraMap K L W.c₄) = (Λ.ω₂ ^ 4)⁻¹ * upper_half_plane_function τ := by
    have e : ι (algebraMap K L W.c₄) = 12 * Λ.g₂ := by
      rw [h2, WeierstrassCurve.map_c₄, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₂, h4, upper_half_plane_function, PeriodPair.g₂]
    ring
  have h_loc_21023 : ι (algebraMap K L W.c₆) = (Λ.ω₂ ^ 6)⁻¹ * upper_half_plane_function_1 τ := by
    have e : ι (algebraMap K L W.c₆) = 216 * Λ.g₃ := by
      rw [h3, WeierstrassCurve.map_c₆, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₃, abv_100, upper_half_plane_function_1, PeriodPair.g₃]
    ring
  have hD : ι (algebraMap K L W.Δ) = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * upper_half_plane_value τ := by
    have e : ι (algebraMap K L W.Δ) = (W.map (ι.comp (algebraMap K L))).Δ := by
      rw [WeierstrassCurve.map_Δ, RingHom.comp_apply]
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [e, WeierstrassCurve.c_relation, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.comp_apply, hlo_110, h_loc_21023, upper_half_plane_value]
    field_simp
  have hX : ι ((e v).xRep 0) + ι (algebraMap K L W.b₂) / 12 = (Λ.ω₂ ^ 2)⁻¹ * modular_torsion_value p v τ := by
    rw [hx v wed_100, sub_add_cancel, modular_torsion_value, ← weierstrass_p_scaled_lattice Λ (period_pair_of_tau τ) Λ.ω₂ hω h]
    congr 1
    rw [scaled_period_vector, hτ', ← mul_div_assoc]
    congr 1
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  fin_cases k
  all_goals
    simp only [weierstrass_point_coordinate, modular_torsion_coordinate, map_mul, map_div₀, map_pow, map_natCast, map_add, map_ofNat,
      hlo_110, h_loc_21023, hD, hX]
    congr 1
  · rw [← mul_div_mul_left (upper_half_plane_function τ * upper_half_plane_function_1 τ * modular_torsion_value p v τ) (upper_half_plane_value τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (upper_half_plane_function τ ^ 2 * modular_torsion_value p v τ ^ 2) (upper_half_plane_value τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (upper_half_plane_function_1 τ * modular_torsion_value p v τ ^ 3) (upper_half_plane_value τ) hk]
    congr 1
    field_simp

end Corollaries_1
