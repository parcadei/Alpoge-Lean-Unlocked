module
public import P.WeierstrassCoordinateLaws_M81398
public import P.ExistsFiniteAlgebraicExceptionalSet_M11253
import P.TorsionPointBoundOfSzpiro_M98598
import P.EqZeroIffMemLattice_M64649
import P.ExistsPeriodEndomorphism_M47382
import P.SharpSzpiroConjectureHolds_M47446
import P.HalfPeriodCubicEqZero_M83996

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def x_coord {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def affine_y {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def weierstrass_curve_of_coeffs {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma map_weierstrass_model {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (weierstrass_curve_of_coeffs a b).map σ = weierstrass_curve_of_coeffs (σ a) (σ b) := by
  ext <;> simp [weierstrass_curve_of_coeffs, map_div₀, map_ofNat]

private lemma period_pair_for_associated_curve (M : PeriodPair) :
    is_period_pair (weierstrass_curve_of_coeffs M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [weierstrass_curve_of_coeffs, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem exists_extension_for_period_invariants {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), extends_prime_valuation ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := sharp_szpiro_conjecture_holds_1
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (weierstrass_curve_of_coeffs a b).map σ with h_loc_13171
  have h_loc_20057 : C = weierstrass_curve_of_coeffs M.g₂ M.g₃ := map_weierstrass_model σ a b
  have hL : is_period_pair C M := h_loc_20057 ▸ period_pair_for_associated_curve M
  have hΔ : (weierstrass_curve_of_coeffs a b).Δ ≠ 0 := by
    intro h
    apply ((weierstrass_meromorphic_bound_holds hF) M).1
    have hC : C.Δ = 0 := by rw [h_loc_13171, WeierstrassCurve.map_Δ, h, map_zero]
    rw [period_invariant, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := finite_torsion_of_period_pair hF hL hm
  have h_le_4924 : ∀ P ∈ T, IsAlgebraic ℚ (x_coord P) ∧ IsAlgebraic ℚ (affine_y P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact torsion_point_bound_of_szpiro weierstrass_condition_of_lseries hF (weierstrass_curve_of_coeffs a b) σ hΔ hm h hP
  set S := x_coord '' T ∪ affine_y '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have h_lt_1192 : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(h_le_4924 P hP).1, (h_le_4924 P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, ring_hom_ext_of_surjective_mod⟩ := exists_subfield_extending_valuation ι w S hS h_lt_1192
  refine ⟨K, hK, v, ring_hom_ext_of_surjective_mod, hSK (by simp [S]), hSK (by simp [S]), fun z h_le_8158 hz => ?_⟩
  obtain ⟨h, hP⟩ := uniformization_point_eq_some hF hL hz
  have h_le_7061 : weierstrass_uniformization_point C M z ∈ T := by
    change m • weierstrass_uniformization_point C M z = 0
    rw [← show uniformization_hom hF hL z = weierstrass_uniformization_point C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (eq_zero_iff_mem_lattice hF hL _).2 h_le_8158
  have hx : x_coord (weierstrass_uniformization_point C M z) = M.weierstrassP z := by
    rw [hP]
    change weierstrass_uniformization_coordinate C M z = _
    rw [weierstrass_uniformization_coordinate, h_loc_20057]
    simp [weierstrass_curve_of_coeffs, b₂]
  have hy : 2 * affine_y (weierstrass_uniformization_point C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * weierstrass_period_function C M z = _
    rw [weierstrass_period_function, h_loc_20057]
    simp [weierstrass_curve_of_coeffs]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, h_le_7061, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, h_le_7061, rfl⟩))

end Corollaries_1.SubspaceDegree
