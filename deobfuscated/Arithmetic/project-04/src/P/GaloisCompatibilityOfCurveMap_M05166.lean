module
public import P.RootRelationSubgroup_M82107
public import P.ExistsRingEquivOverCountable_M91246
public import P.TorsionPointBoundOfSzpiro_M98598
public import P.MemRangeOfIsAlgebraic_M55368
public import P.MapAffinePointsSome_M50243

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem weierstrass_bound_of_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : torsion_basis_condition (W.map σ) p e)
    (h_mem_2305 : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, map_affine_points_1 (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    scalar_galois_action_on_torsion_1 (W.map f) p := by
  classical
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have h_loc_7737 : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, h_loc_7737, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, map_affine_points_1 ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_point_bound_of_szpiro hU hF W σ hΔ hp.pos hxy hT
      exact algebraic_nonsingular_point_base_change ι hρ hxy hx hy
  have h_loc_17970 : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (h_loc_17970 v)
  let e₀ : (Fin 2 → ZMod p) →+ weierstrass_representation_space (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      map_affine_points_injective ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, map_affine_points_1 ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, wed_100⟩ := he.2 (map_affine_points_1 ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, map_affine_points_injective ι hρ (by rw [he₀, wed_100])⟩
  · obtain ⟨τ, hτ⟩ := exists_ring_equiv_over_countable ι (ι.comp (g : L →+* L))
    have h_loc_13367 : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← h_loc_7737]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact h_loc_13367 (f x)
    obtain ⟨c, hc⟩ := h_mem_2305 τ hW h_loc_13367
    refine ⟨c, fun v => map_affine_points_injective ι hρ ?_⟩
    rw [← galois_compatibility_of_curve_map (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end Corollaries_1
