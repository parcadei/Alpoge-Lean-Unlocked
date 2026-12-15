module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma exists_galois_lift (ι : L →ₐ[F] AlgebraicClosure F) (σ : L ≃ₐ[F] L) :
    ∃ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι = ι.comp (σ : L →ₐ[F] L) := by
  let _ : Algebra L (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  exact ⟨σ.liftNormal (AlgebraicClosure F),
    AlgHom.ext fun x => σ.liftNormal_commutes (AlgebraicClosure F) x⟩

private lemma modulus_smul_eq_zero {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

private lemma compare_torsion_embeddings {W : WeierstrassCurve F} {p : ℕ} [NeZero p] {K : Type} [Field K]
    [Algebra F K] (ι : L →ₐ[F] K) {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    (he : Function.Injective e) {e' : (Fin 2 → ZMod p) →+ (W.baseChange K).toAffine.Point}
    (lie_bracket_eq_zero_of_ne : ∀ T, p • T = 0 → T ∈ e'.range) (T : (W.baseChange K).toAffine.Point) (hT : p • T = 0) :
    T ∈ ((WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e).range := by
  set A := (WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e
  have hA : Function.Injective A := (WeierstrassCurve.Affine.Point.map_injective ι).comp he
  have hex : ∀ v, ∃ a, e' a = A v := fun v =>
    lie_bracket_eq_zero_of_ne (A v) (by rw [← map_nsmul, modulus_smul_eq_zero, map_zero])
  choose φ hφ using hex
  have h_loc_2392 : Function.Injective φ := fun v w h => hA (by rw [← hφ, ← hφ, h])
  obtain ⟨a, rfl⟩ := lie_bracket_eq_zero_of_ne T hT
  obtain ⟨v, rfl⟩ := (Finite.injective_iff_surjective.mp h_loc_2392) a
  exact ⟨v, (hφ v).symm⟩

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem affine_point_embedding_comparison {W₁ W₂ : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (h : embedded_tuple_valuation_approximation W₁ W₂ p) (e₁ : (Fin 2 → ZMod p) →+ (W₁.baseChange L).toAffine.Point)
    (e₂ : (Fin 2 → ZMod p) →+ (W₂.baseChange L).toAffine.Point) (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) (h_loc_17232 : ∀ T, p • T = 0 → T ∈ e₁.range)
    (h_loc_4910 : ∀ T, p • T = 0 → T ∈ e₂.range) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det ≠ 0 ∧ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      torsion_action_compatible e₁ σ M₁ → torsion_action_compatible e₂ σ M₂ → ψ * M₁ = M₂ * ψ := by
  obtain ⟨f₁, f₂, ⟨hf₁, hf₁'⟩, ⟨hf₂, hf₂'⟩, hc⟩ := h
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  set A₁ := (WeierstrassCurve.Affine.Point.map (W' := W₁) ι).comp e₁ with h_arg_14602
  set A₂ := (WeierstrassCurve.Affine.Point.map (W' := W₂) ι).comp e₂ with h_arg_2667
  have hA₂ : Function.Injective A₂ := (WeierstrassCurve.Affine.Point.map_injective ι).comp he₂
  have h₁ : ∀ v, ∃ a, f₁ a = A₁ v := fun v =>
    hf₁' (A₁ v) (by rw [← map_nsmul, modulus_smul_eq_zero, map_zero])
  choose φ hφ using h₁
  have h_loc_2392 : Function.Injective φ := fun v w hvw =>
    ((WeierstrassCurve.Affine.Point.map_injective ι).comp he₁) (by
      change A₁ v = A₁ w
      rw [← hφ, ← hφ, hvw])
  have h₂ : ∀ v, ∃ w, A₂ w = f₂ (φ v) := fun v =>
    compare_torsion_embeddings ι he₂ hf₂' _ (by rw [← map_nsmul, modulus_smul_eq_zero, map_zero])
  choose g hg using h₂
  have h_loc_6579 : ∀ v w, g (v + w) = g v + g w := fun v w => hA₂ (by
    rw [map_add, hg, hg, hg, ← map_add]
    congr 1
    exact hf₁ (by rw [map_add, hφ, hφ, hφ, map_add]))
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g, map_zero' := hA₂ (by
        rw [hg, map_zero]
        have : φ 0 = 0 := hf₁ (by rw [hφ, map_zero, map_zero])
        rw [this, map_zero]), map_add' := h_loc_6579 }
  have h_ne_zero_631 : Function.Injective G := fun v w hvw => h_loc_2392 (hf₂ (by
    rw [← hg, ← hg]
    exact congrArg A₂ hvw))
  set ψ := LinearMap.toMatrix' (G.toZModLinearMap p) with h_loc_18013
  have hψ : ∀ v, ψ *ᵥ v = g v := fun v => by
    rw [h_loc_18013, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨ψ, ?_, ?_⟩
  · have hinj : Function.Injective ψ.mulVec := fun v w hvw => h_ne_zero_631 (by
      change g v = g w
      rw [← hψ, ← hψ, hvw])
    exact ((Matrix.isUnit_iff_isUnit_det ψ).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  · intro σ M₁ M₂ hM₁ hM₂
    obtain ⟨τ, hτ⟩ := exists_galois_lift ι σ
    have key : ∀ {W : WeierstrassCurve F}
        (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        torsion_action_compatible e σ M → ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) ι (e (M *ᵥ v)) =
          galois_action_on_points W τ (WeierstrassCurve.Affine.Point.map (W' := W) ι (e v)) := by
      intro W e M hM v
      rw [← hM v, galois_action_on_points, WeierstrassCurve.Affine.Point.map_map,
        WeierstrassCurve.Affine.Point.map_map, hτ]
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hψ, hψ]
    apply hA₂
    rw [hg]
    change f₂ (φ (M₁ *ᵥ v)) = WeierstrassCurve.Affine.Point.map (W' := W₂) ι (e₂ (M₂ *ᵥ g v))
    rw [key e₂ M₂ hM₂]
    change f₂ (φ (M₁ *ᵥ v)) = galois_action_on_points W₂ τ (A₂ (g v))
    rw [hg]
    refine (hc τ _ _ ?_).symm
    rw [hφ, hφ]
    exact (key e₁ M₁ hM₁ v).symm

end Corollaries_1
