module
public import P.ExistsFiniteGaloisExtensionContaining_M50438

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def affine_point_coordinates_1 {F : Type} [Field F] {W : WeierstrassCurve F} :
    weierstrass_representation_space W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma point_descends_of_coordinates_mem {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : weierstrass_representation_space W)
    (hT : ∀ x ∈ affine_point_coordinates_1 T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [affine_point_coordinates_1])
  have hy : y ∈ L := hT y (by simp [affine_point_coordinates_1])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem scalar_galois_action_on_torsion (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galois_action_on_points W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (h_loc_24651 : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι h_loc_24651 = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨h_loc_19327, hfin, h_loc_19729, hS⟩ := exists_finite_galois_extension_containing_1 F
    (insert u (Finset.univ.biUnion fun a ↦ affine_point_coordinates_1 (e a)))
  have : NumberField h_loc_19327 := NumberField.of_module_finite F h_loc_19327
  let _ : DecidableEq h_loc_19327 := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) h_loc_19327.val).range := fun a ↦
    point_descends_of_coordinates_mem h_loc_19327 (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) h_loc_19327.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange h_loc_19327).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have hme_113 : ∀ a, Affine.Point.map (W' := W) h_loc_19327.val (eL a) = e a := hg
  have h_inj_50 : Function.Injective eL := fun a b hab ↦ he (by rw [← hme_113, ← hme_113, hab])
  refine ⟨h_loc_19327, inferInstance, inferInstance, inferInstance, h_loc_19729, h_loc_19327.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, hme_113, h_inj_50, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp h_loc_19327.val =
      h_loc_19327.val.comp (σ : h_loc_19327 →ₐ[F] h_loc_19327) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : h_loc_19327 →ₐ[F] h_loc_19327) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, hme_113, hme_113]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have h_inj_80 : Function.Injective (Affine.Point.map (W' := W) (σ : h_loc_19327 →ₐ[F] h_loc_19327)) :=
    Affine.Point.map_injective _
  exact ha (h_inj_50 (h_inj_80 (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end Corollaries_1
