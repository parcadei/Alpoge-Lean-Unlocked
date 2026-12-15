module
public import P.RootRelationSubgroup_M82107
public import P.ExistsRingEquivOverCountable_M91246
public import P.TorsionPointBoundOfSzpiro_M98598
public import P.MemRangeOfIsAlgebraic_M55368

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem algebraic_nonsingular_point_base_change {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, map_affine_points_1 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := mem_range_of_is_algebraic ι hx
  obtain ⟨y', rfl⟩ := mem_range_of_is_algebraic ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem galois_compatibility_of_curve_map {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (h_loc_11267 : ∀ x, τ (ι x) = ι (g x)) (P : weierstrass_representation_space W) :
    map_affine_points_1 τ hτ (map_affine_points_1 ι hι P) = map_affine_points_1 ι hι (galois_action_on_points W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (galois_action_on_points W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := map_affine_points_some_1 ι hι hxy
    obtain ⟨h₂, e₂⟩ := map_affine_points_some_1 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, galois_action_on_points W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := map_affine_points_some_1 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨h_loc_11267 x, h_loc_11267 y⟩

theorem exists_torsion_basis_of_surjectivity (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : mod_prime_surjectivity W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, torsion_basis_condition (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          map_affine_points_1 (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have h_loc_1362 : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, h_loc_1362]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(map_affine_points_1 ι hρ).comp e₀, ⟨(map_affine_points_injective ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_point_bound_of_szpiro hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := algebraic_nonsingular_point_base_change ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        map_affine_points_injective ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, wed_100⟩ := hr₀ P hpP
      exact ⟨v, by simp [wed_100, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := exists_ring_equiv_over_countable ι (ι.comp (g' : K →+* K))
    have h_loc_21455 : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← h_loc_1362]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, h_loc_21455]
    refine ⟨τ, hW, h_loc_21455, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [galois_compatibility_of_curve_map W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end Corollaries_1
