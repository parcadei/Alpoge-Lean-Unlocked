module
public import P.MatrixFactor_M98314
public import P.ExistsRingEquivOverCountable_M91246
public import P.TorsionPointBoundOfSzpiro_M98598
public import P.MemRangeOfIsAlgebraic_M55368
public import P.ExistsPeriodEndomorphism_M47382
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem exists_lift_of_algebraic_affine_point {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, map_affine_points_1 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := mem_range_of_is_algebraic ι hx
  obtain ⟨y', rfl⟩ := mem_range_of_is_algebraic ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem affine_point_galois_compatibility {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (h_loc_11267 : ∀ x, τ (ι x) = ι (g x)) (P : weierstrass_representation_space W₁) :
    map_affine_points_1 τ hτ (map_affine_points_1 ι hι P) = map_affine_points_1 ι hι (galois_action_on_points W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (galois_action_on_points W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := map_affine_points_some_1 ι hι hxy
    obtain ⟨h₂, e₂⟩ := map_affine_points_some_1 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, galois_action_on_points W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := map_affine_points_some_1 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨h_loc_11267 x, h_loc_11267 y⟩

theorem torsion_descent_of_stabilizer (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      map_affine_points_1 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : weierstrass_representation_space (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, galois_action_on_points (W.map f) g T ∈ AddSubgroup.zmultiples T := by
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
  obtain ⟨T, hT⟩ : ∃ T, map_affine_points_1 ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_point_bound_of_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact exists_lift_of_algebraic_affine_point ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (map_affine_points_injective ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_ring_equiv_over_countable ι (ι.comp (g : L →+* L))
  have h_loc_13367 : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← h_loc_7737]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact h_loc_13367 (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW h_loc_13367)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, map_affine_points_injective ι hρ ?_⟩
  rw [map_zsmul, hk, affine_point_galois_compatibility (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem torsion_stabilizer_bound {B : ℕ → ℕ} (hB : elliptic_bound_condition B) (hΔ : W.Δ ≠ 0) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      map_affine_points_1 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := torsion_descent_of_stabilizer hΔ σ f κ hf P hP hstab
  have h_ne_zero_1092 : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have h_loc_767 : weierstrass_curve_condition_1 (W.map f) := fun σ' L hL α hα =>
    commute_adjoin_of_commute_pow (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m h_ne_zero_1092 h_loc_767 hm hTs

end Corollaries_1.SubspaceDegree
