module
public import P.GaloisActionMemRange_M20275
public import P.EqOrEqNegOfXEq_M53428
public import P.VariableChangeParametersUnique_M58742
public import P.ExistsGaloisRestrictionHom_M49450

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem map_point_tower {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem point_map_of_forall_fixed {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem exists_point_equiv_of_variable_change (h_subset_27 : serre_uniformity_statement) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact h_subset_27 L A C

private theorem j_inv_eq_j {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    jInv_1 E = E.j := by
  rw [WeierstrassCurve.j_eq, jInv_1, div_eq_inv_mul]

private theorem j_invariant_map {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    jInv_1 (E.map f) = f (jInv_1 E) := by
  simp only [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem torsion_transfer_of_equal_j (h_subset_27 : serre_uniformity_statement) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (jInv_1 V) = jInv_1 W) (degree_budget : jInv_1 W ≠ 0) (hj₁ : jInv_1 W ≠ 1728)
    {polynomial_eval_at_point : (Fin 2 → ZMod p) →+ weierstrass_representation_space V} (h_mem_1664 : torsion_basis_condition_1 V p polynomial_eval_at_point) :
    ∃ (hlo_145 : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) (h_le_6316 : torsion_basis_condition_1 W p hlo_145)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((torsion_galois_representation_2 h_mem_1664).comp ρ).range.relIndex (torsion_galois_representation_2 h_mem_1664).range ≤ finrank K F ∧
        ∀ σ, torsion_galois_representation_2 h_mem_1664 (ρ σ) = torsion_galois_representation_2 h_le_6316 σ ∨ torsion_galois_representation_2 h_mem_1664 (ρ σ) = -torsion_galois_representation_2 h_le_6316 σ := by
  obtain ⟨ι, ρ, h_loc_2492, h_le_1312, hρ⟩ := exists_galois_restriction_hom K F
  have h_subset_104 : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have h_ne_zero_542 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have h_loc_16286 : jInv_1 (V.baseChange (AlgebraicClosure F)) = jInv_1 (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, j_invariant_map, j_invariant_map, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_subset_104⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_ne_zero_542⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← j_inv_eq_j, ← j_inv_eq_j, h_loc_16286])
  obtain ⟨ψ, hψ⟩ := exists_point_equiv_of_variable_change h_subset_27 hC
  let h_loc_6479 : weierstrass_representation_space V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have h_le_1956 : Function.Injective h_loc_6479 := WeierstrassCurve.Affine.Point.map_injective _
  have h_surj_25 : Function.Surjective h_loc_6479 := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [h_loc_6479]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact point_map_of_forall_fixed _ (fun x ↦ by simp) Q⟩
  let hlo_145 : (Fin 2 → ZMod p) →+ weierstrass_representation_space W := ψ.symm.toAddMonoidHom.comp (h_loc_6479.comp polynomial_eval_at_point)
  have h_le_6316 : torsion_basis_condition_1 W p hlo_145 := by
    refine ⟨ψ.symm.injective.comp (h_le_1956.comp h_mem_1664.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := h_surj_25 (ψ T)
    have hQp : p • Q = 0 := h_le_1956 (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := h_mem_1664.2 Q hQp
    exact ⟨v, by simp [hlo_145, hQ]⟩
  refine ⟨hlo_145, h_le_6316, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (torsion_galois_representation_2 h_mem_1664).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h_le_1312) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have h_le_3896 : jInv_1 (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (jInv_1 W) :=
    j_invariant_map W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ degree_budget <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← h_le_3896, ← h_loc_16286, jInv_1, h, map_zero]; simp
  have h_loc_21644 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← h_le_3896, ← h_loc_16286, jInv_1, map_ofNat, div_eq_iff h_subset_104]
      linear_combination -hrel
  have h_loc_25095 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have h_le_1695 : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have h_loc_12284 : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← h_le_1695, WeierstrassCurve.map_variableChange, hC, h_loc_12284]
    exact variable_change_parameters_unique hc₄ h_loc_21644 hC hC'
  let h_loc_6927 : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, h_loc_6479 (galois_action_on_points V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (h_loc_6927 σ) (h_loc_6479 Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (h_loc_6927 σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (h_loc_2492 σ)
    simp only [h_loc_6479, galois_action_on_points, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, galois_action_on_points W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_loc_6927 σ) R) ∨
      galois_action_on_points W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_loc_6927 σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := h_loc_25095 σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_loc_6927 σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have h_le_396 : galois_action_on_points W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine eq_or_eq_neg_of_x_eq_1 h_le_396 hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, map_point_tower] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have h_mem_1062 : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [map_point_tower]
    refine mul_left_cancel₀ h_mem_1062 ?_
    simp only [h_loc_6927, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, galois_action_on_points W σ (hlo_145 v) = hlo_145 ((torsion_galois_representation_2 h_mem_1664 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      galois_action_on_points W σ (hlo_145 v) = -hlo_145 ((torsion_galois_representation_2 h_mem_1664 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : hlo_145 ((torsion_galois_representation_2 h_mem_1664 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (h_loc_6927 σ) (h_loc_6479 (polynomial_eval_at_point v))) := by
      simp only [hlo_145, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← torsion_representation_apply, hA]
    rw [h]
    exact hB σ (h_loc_6479 (polynomial_eval_at_point v))
  rcases eq_or_eq_neg_of_pointwise ((galois_action_on_points W σ).comp hlo_145)
      (hlo_145.comp (Matrix.mulVecLin (torsion_galois_representation_2 h_mem_1664 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (torsion_galois_representation_eq_of_action h_le_6316 fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [torsion_galois_representation_eq_of_action h_le_6316 (g := -torsion_galois_representation_2 h_mem_1664 (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end Corollaries_1.SubspaceDegree
