module
public import P.RootRelationSubgroup_M82107
public import P.ExistsClosureAutomorphism_M97793
public import P.TorsionPointBoundOfSzpiro_M98598
public import P.MemRangeOfIsAlgebraic_M55368

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

private theorem galois_compatibility_of_curve_map {F : Type} [Field F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    (τ : ℂ →+* ℂ) (h : (W.map σ).map τ = W.map σ)
    (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (hg : ∀ x, ι (g x) = τ (ι x))
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point) :
    map_affine_points_1 τ h (map_affine_points_1 ι hW P) = map_affine_points_1 ι hW (Point.map (W' := W) g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change map_affine_points_1 τ h (map_affine_points_1 ι hW 0) = map_affine_points_1 ι hW (Point.map (W' := W) g 0)
    simp only [map_zero]
  · obtain ⟨h₁, e₁⟩ := map_affine_points_some_1 ι hW hxy
    obtain ⟨h₂, e₂⟩ := map_affine_points_some_1 τ h h₁
    obtain ⟨h₃, e₃⟩ := map_affine_points_some_1 ι hW
      ((W.toAffine.baseChange_nonsingular g.injective x y).mpr hxy)
    rw [e₁, e₂, Point.map_some, e₃]
    simp only [Point.some.injEq]
    exact ⟨(hg x).symm, (hg y).symm⟩

private theorem curve_uniformization_of_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3)
    {F : Type} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) {p : ℕ} (hp : p.Prime)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    torsion_basis_condition (W.map σ) p ((map_affine_points_1 ι hW).comp e) := by
  refine ⟨(map_affine_points_injective ι hW).comp he.1, ?_⟩
  rintro (_ | ⟨x, y, hxy⟩) hT
  · exact zero_mem _
  obtain ⟨hx, hy⟩ := torsion_point_bound_of_szpiro hU hF W σ hΔ hp.pos hxy hT
  obtain ⟨x₀, rfl⟩ := RingHom.mem_range.mp (mem_range_of_is_algebraic ι hx)
  obtain ⟨y₀, rfl⟩ := RingHom.mem_range.mp (mem_range_of_is_algebraic ι hy)
  have hxy' := hxy
  rw [← hW] at hxy'
  have h₀ := (((W.baseChange (AlgebraicClosure F)).toAffine.map_nonsingular ι.injective x₀ y₀).1
    hxy')
  obtain ⟨h₁, e₁⟩ := map_affine_points_some_1 ι hW h₀
  have hP : map_affine_points_1 ι hW (.some x₀ y₀ h₀) = .some (ι x₀) (ι y₀) hxy := e₁
  have hp₀ : p • (Point.some x₀ y₀ h₀ : (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 :=
    map_affine_points_injective ι hW (by rw [map_nsmul, hP, hT, map_zero])
  obtain ⟨a, ha⟩ := he.2 _ hp₀
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, hP]⟩

theorem exists_torsion_bases (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_loc_5479 : W₂.Δ ≠ 0)
    (σ : F →+* ℂ) {p : ℕ} (hp : p.Prime) (h : embedded_tuple_valuation_approximation W₁ W₂ p) :
    ∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.map σ).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.map σ).toAffine.Point),
      torsion_basis_condition (W₁.map σ) p e₁ ∧ torsion_basis_condition (W₂.map σ) p e₂ ∧
      ∀ (τ : ℂ ≃+* ℂ) (h₁ : (W₁.map σ).map (τ : ℂ →+* ℂ) = W₁.map σ)
        (h₂ : (W₂.map σ).map (τ : ℂ →+* ℂ) = W₂.map σ), (τ : ℂ →+* ℂ).comp σ = σ →
        ∀ a b, map_affine_points_1 (τ : ℂ →+* ℂ) h₁ (e₁ a) = e₁ b →
          map_affine_points_1 (τ : ℂ →+* ℂ) h₂ (e₂ a) = e₂ b := by
  classical
  obtain ⟨e₁, e₂, hb₁, hb₂, hc⟩ := h
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hι : ι.comp (algebraMap F _) = σ := by
    ext x
    exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x
  have hW (W : WeierstrassCurve F) : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hι]
  refine ⟨(map_affine_points_1 ι (hW W₁)).comp e₁, (map_affine_points_1 ι (hW W₂)).comp e₂,
    curve_uniformization_of_szpiro hU hF W₁ hΔ₁ σ ι (hW W₁) hp e₁ hb₁,
    curve_uniformization_of_szpiro hU hF W₂ h_loc_5479 σ ι (hW W₂) hp e₂ hb₂, ?_⟩
  intro τ h₁ h₂ hτ a b hab
  obtain ⟨g, hg⟩ := exists_closure_automorphism σ ι hι τ hτ
  simp only [AddMonoidHom.comp_apply] at hab ⊢
  rw [galois_compatibility_of_curve_map W₁ σ ι (hW W₁) _ h₁ g hg] at hab
  rw [galois_compatibility_of_curve_map W₂ σ ι (hW W₂) _ h₂ g hg]
  exact congrArg _ (hc g a b (map_affine_points_injective ι (hW W₁) hab))

end Corollaries_1
