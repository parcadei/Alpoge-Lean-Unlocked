module

public import P.QuotientWeierstrassCurve_M83332

@[expose] public section

namespace Corollaries_1

open NumberField WeierstrassCurve

open Classical in
theorem exists_period_pair_of_torsion {L : Type} [Field L] [NumberField L] (hU : sharp_szpiro_conjecture_4)
    (hA : serre_uniformity_question_1) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), is_period_pair (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have h_loc_21985 : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ h_loc_21985
  obtain ⟨φ, h_surj_15, h_loc_3979, h_loc_20884⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := h_surj_15 (ι P)
  have h_loc_8439 : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (h_loc_3979 z).mpr h
  refine ⟨Lp, z, hLp, h_loc_8439, ?_, ?_⟩
  · apply (h_loc_3979 _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := h_loc_20884 z h_loc_8439
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have h_loc_12110 : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [h_loc_12110, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end Corollaries_1
