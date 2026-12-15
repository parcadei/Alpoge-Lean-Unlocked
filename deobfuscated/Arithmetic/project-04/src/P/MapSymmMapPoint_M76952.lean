module
public import P.PointsGaloisRelated_M48646

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open AbcStatement_1 Module Matrix WeierstrassCurve
open scoped Classical

variable {F : Type} [Field F]

private lemma affine_point_congr_2 {K : Type} [Field K] {C : WeierstrassCurve K} {x y x' y' : K}
    (h : C.toAffine.Nonsingular x y) (h' : C.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

private lemma mapped_point_compatibility [Algebra F Algebraic_1] (W : WeierstrassCurve F)
    (σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1) (h_loc_14500 : Algebraic_1 ≃ₐ[F] Algebraic_1) (hσ : ∀ x, h_loc_14500 x = σ x)
    (P : (W.baseChange Algebraic_1).toAffine.Point) :
    points_galois_related σ P (Affine.Point.map (W' := W) (h_loc_14500 : Algebraic_1 →ₐ[F] Algebraic_1) P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [Affine.Point.map_some]
    have H := (Affine.baseChange_nonsingular (W := W.toAffine)
      (f := (h_loc_14500 : Algebraic_1 →ₐ[F] Algebraic_1)) h_loc_14500.injective x y).mpr hxy
    exact Or.inr ⟨x, y, hxy, by simpa [hσ] using H, rfl, affine_point_congr_2 _ _ (by simp [hσ]) (by simp [hσ])⟩

private lemma map_symm_map_point {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) (Affine.Point.map (W' := W) (τ : K →ₐ[F] L) P) =
      P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · exact affine_point_congr_2 _ _ (by simp) (by simp)

private lemma galois_action_conjugation {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (τ : K ≃ₐ[F] L) (σ₀ : K ≃ₐ[F] K) (h_loc_14500 : L ≃ₐ[F] L)
    (h : ((τ : K →ₐ[F] L).comp (σ₀ : K →ₐ[F] K)).comp (τ.symm : L →ₐ[F] K) = h_loc_14500)
    (P : (W.baseChange L).toAffine.Point) :
    Affine.Point.map (W' := W) (τ : K →ₐ[F] L) (Affine.Point.map (W' := W) (σ₀ : K →ₐ[F] K)
      (Affine.Point.map (W' := W) (τ.symm : L →ₐ[F] K) P)) =
      Affine.Point.map (W' := W) (h_loc_14500 : L →ₐ[F] L) P := by
  rw [Affine.Point.map_map, Affine.Point.map_map, h]

private lemma restrict_scalars_finrank_eq_mul [NumberField F] [Algebra F Algebraic_1]
    [IsScalarTower ℚ F Algebraic_1] (L : IntermediateField F Algebraic_1) [FiniteDimensional F L] :
    FiniteDimensional ℚ (L.restrictScalars ℚ) ∧
      finrank ℚ (L.restrictScalars ℚ) = finrank ℚ F * finrank F L := by
  let φ : L.restrictScalars ℚ ≃ₗ[ℚ] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  exact ⟨φ.symm.finiteDimensional, φ.finrank_eq.trans (Module.finrank_mul_finrank ℚ F L).symm⟩

theorem weierstrass_number_field_bound_6 : weierstrass_period_bound := by
  intro h_loc_5159 F _ _ ι W p _ e hp he hlo_136 h_loc_15676
  let _ : Algebra F Algebraic_1 := ι.toAlgebra
  have : IsScalarTower ℚ F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic F Algebraic_1 :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  have : IsAlgClosure F Algebraic_1 := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  let τ : AlgebraicClosure F ≃ₐ[F] Algebraic_1 := IsAlgClosure.equiv F _ _
  let h_loc_14511 : (W.map ι).toAffine.Point →+ weierstrass_representation_space W :=
    Affine.Point.map (W' := W) (τ.symm : Algebraic_1 →ₐ[F] AlgebraicClosure F)
  let toA : weierstrass_representation_space W →+ (W.map ι).toAffine.Point :=
    Affine.Point.map (W' := W) (τ : AlgebraicClosure F →ₐ[F] Algebraic_1)
  have hto : ∀ P : (W.map ι).toAffine.Point, toA (h_loc_14511 P) = P := map_symm_map_point W τ.symm
  have h_loc_18252 : ∀ P, h_loc_14511 (toA P) = P := map_symm_map_point W τ
  let e₀ : (Fin 2 → ZMod p) →+ weierstrass_representation_space W := h_loc_14511.comp e
  have denominator_mul_height_le_prod : torsion_basis_condition_1 W p e₀ := by
    refine ⟨(Affine.Point.map_injective _).comp he, fun T hT => ?_⟩
    obtain ⟨a, ha⟩ := hlo_136 (toA T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨a, show h_loc_14511 (e a) = T by rw [ha, h_loc_18252]⟩
  obtain ⟨K₀, A, hfd, exists_weighted_homogeneous_monic_relation, hA, hact⟩ := h_loc_5159 F W p e₀ hp denominator_mul_height_le_prod h_loc_15676
  let L : IntermediateField F Algebraic_1 := K₀.map (τ : AlgebraicClosure F →ₐ[F] Algebraic_1)
  have hLK : finrank F L = finrank F K₀ :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] Algebraic_1)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional F L :=
    (IntermediateField.equivMap K₀ (τ : AlgebraicClosure F →ₐ[F] Algebraic_1)).toLinearEquiv.finiteDimensional
  obtain ⟨h_arg_7842, hrk⟩ := restrict_scalars_finrank_eq_mul L
  have hmem : ∀ x ∈ K₀, τ x ∈ L.restrictScalars ℚ := fun x hx =>
    (IntermediateField.mem_restrictScalars ℚ).mpr ⟨x, hx, rfl⟩
  have hι : ∀ t, ι t ∈ L.restrictScalars ℚ := fun t => by
    have h := hmem _ (K₀.algebraMap_mem t)
    rwa [AlgEquiv.commutes] at h
  refine ⟨L.restrictScalars ℚ, A, hι, h_arg_7842, ?_, hA, fun σ hσ => ?_⟩
  · rw [hrk, hLK, mul_comm]
    exact Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let h_loc_14500 : Algebraic_1 ≃ₐ[F] Algebraic_1 :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun t => hσ _ (hι t)
  let σ₀ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (τ.trans h_loc_14500).trans τ.symm
  have h_ne_zero_819 : σ₀ ∈ K₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : h_loc_14500 (τ x) = τ x := hσ _ (hmem x hx)
    simp [σ₀, this]
  obtain ⟨g, hgA, hgu, hg⟩ := hact σ₀ h_ne_zero_819
  refine ⟨g, hgA, hgu, fun a => ?_⟩
  have h1 : toA (galois_action_on_points W σ₀ (h_loc_14511 (e a))) = e (a ᵥ* g) := by
    rw [show galois_action_on_points W σ₀ (h_loc_14511 (e a)) = e₀ (a ᵥ* g) from hg a]
    exact hto _
  have hcomp : ((τ : AlgebraicClosure F →ₐ[F] Algebraic_1).comp
      (σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)).comp (τ.symm : Algebraic_1 →ₐ[F] AlgebraicClosure F) =
        (h_loc_14500 : Algebraic_1 →ₐ[F] Algebraic_1) := AlgHom.ext fun x => by simp [σ₀]
  have h2 : toA (galois_action_on_points W σ₀ (h_loc_14511 (e a))) =
      Affine.Point.map (W' := W) (h_loc_14500 : Algebraic_1 →ₐ[F] Algebraic_1) (e a) :=
    galois_action_conjugation W τ σ₀ h_loc_14500 hcomp (e a)
  rw [← h1, h2]
  exact mapped_point_compatibility W σ h_loc_14500 (fun _ => rfl) (e a)

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
