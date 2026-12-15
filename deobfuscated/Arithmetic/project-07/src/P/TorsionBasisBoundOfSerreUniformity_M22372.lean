module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma affine_point_map_base_change_1 {W : WeierstrassCurve F} (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) P = P := by
  cases P <;> rfl

private lemma torsion_action_one {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) : torsion_action_compatible e 1 1 := by
  intro v
  rw [affine_point_map_base_change_1, Matrix.one_mulVec]

private lemma torsion_action_compatible_mul {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ τ : L ≃ₐ[F] L}
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : torsion_action_compatible e σ M)
    (hτ : torsion_action_compatible e τ N) : torsion_action_compatible e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) := by
    ext x
    rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private lemma torsion_action_compatible_inv {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {g : GL (Fin 2) (ZMod p)} (hσ : torsion_action_compatible e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    torsion_action_compatible e σ⁻¹ ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  intro v
  have wed_100 : v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec
      (((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hc : ((σ⁻¹ : L ≃ₐ[F] L) : L →ₐ[F] L).comp (σ : L →ₐ[F] L) =
      ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) := by
    ext x
    exact σ.symm_apply_apply x
  conv_lhs => rw [wed_100, ← hσ, WeierstrassCurve.Affine.Point.map_map, hc, affine_point_map_base_change_1]

private lemma exists_compatible_galois_element {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ torsion_representation_subgroup e) :
    ∃ σ : L ≃ₐ[F] L, torsion_action_compatible e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, torsion_action_one e⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨σ * τ, by rw [Units.val_mul]; exact torsion_action_compatible_mul hσ hτ⟩
  | inv x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    exact ⟨σ⁻¹, torsion_action_compatible_inv hσ⟩

private lemma torsion_basis_of_injective {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e₀ e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W} (h₀ : torsion_basis_condition_1 W p e₀)
    (he : Function.Injective e) : torsion_basis_condition_1 W p e := by
  have hsub : ∀ f : (Fin 2 → ZMod p) →+ weierstrass_representation_space W,
      Set.range f ⊆ {T | p • T = 0} := by
    rintro f _ ⟨v, rfl⟩
    have wed_100 : p • v = 0 := by
      ext i
      simp
    simp only [Set.mem_ofPred_eq, ← map_nsmul, wed_100, map_zero]
  have h_loc_11371 : Set.range e₀ = {T | p • T = 0} :=
    Set.Subset.antisymm (hsub e₀) fun T hT => h₀.2 T hT
  have heq : Set.range e = {T | p • T = 0} := by
    refine Set.eq_of_subset_of_ncard_le (hsub e) ?_ (h_loc_11371 ▸ Set.finite_range e₀)
    rw [← h_loc_11371, Set.ncard_range_of_injective h₀.1, Set.ncard_range_of_injective he]
  refine ⟨he, fun T hT => ?_⟩
  have hT' : T ∈ Set.range e := by
    rw [heq]
    exact hT
  exact hT'

variable [NumberField F] [hL : NumberField L] [local_measure_eq : FiniteDimensional F L] [IsGalois F L]
include hL local_measure_eq

theorem torsion_basis_bound_of_serre_uniformity (h_loc_17789 : torsion_basis_product_formula) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (lie_bracket_eq_zero_of_ne : ∀ T, p • T = 0 → T ∈ e.range) (h : ¬ mod_prime_surjectivity W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ torsion_representation_subgroup e := by
  have _ := lie_bracket_eq_zero_of_ne
  have _ := hL
  have _ := local_measure_eq
  intro hs
  apply h
  obtain ⟨e₀, he₀, -⟩ := h_loc_17789 F W p hΔ hp
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨(WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e,
    torsion_basis_of_injective he₀
      ((WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he), fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_compatible_galois_element (hs g)
  refine ⟨σ.liftNormal (AlgebraicClosure F), fun v => ?_⟩
  have hc : ((σ.liftNormal (AlgebraicClosure F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι = ι.comp (σ : L →ₐ[F] L) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  simp only [galois_action_on_points, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hc]
  rw [← WeierstrassCurve.Affine.Point.map_map, hσ v]
  rfl

end Corollaries_1
