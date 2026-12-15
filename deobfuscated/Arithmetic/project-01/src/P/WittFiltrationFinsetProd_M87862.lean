import P.PadicRowComparison_M17601
import P.ExistsMarkedCurveFamily_M41704
import P.RingMapCompCompatible_M60010
import P.EncardGeOfShortVector_M94952

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.projective_weierstrass_point_condition

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem geometrically_integral_tensor (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev witt_filtration_finset_prod (A B : AbelianVariety_1 K) : AbelianVariety_1 K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := geometrically_integral_tensor _ _

def product_points_add_equiv (A B : AbelianVariety_1 K) {R : Type} [CommRing R] (i : K →+* R) :
    (witt_filtration_finset_prod A B).poi_100 i ≃+ A.poi_100 i × B.poi_100 i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem card_nsmul_ker_prod {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
    (e : G ≃+ H₁ × H₂) (n : ℕ) : Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H₁) n).ker * Nat.card (nsmulAddMonoidHom (α := H₂) n).ker := by
  have mem : ∀ {H : Type} [AddCommGroup H] (y : H), y ∈ (nsmulAddMonoidHom (α := H) n).ker ↔ n • y = 0 :=
    fun y => by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  have key (x : G) : n • x = 0 ↔ n • e x = 0 := by rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨(e x).1, (mem _).2 (congrArg Prod.fst ((key x).1 ((mem _).1 x.2)))⟩,
        ⟨(e x).2, (mem _).2 (congrArg Prod.snd ((key x).1 ((mem _).1 x.2)))⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), (mem _).2 ((key _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext ((mem _).1 y.1.2) ((mem _).1 y.2.2)))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }

private def abelian_variety_of_base_data (A : AbelianVariety_1 K) : int_106.Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem abelian_product_dim {K : Eff_100.Equ_100} (A B : AbelianVariety_1 K) : (witt_filtration_finset_prod A B).dim = A.dim + B.dim := by
  have T := PairedCoreHypotheses.field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.poi_100 i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (abelian_variety_of_base_data A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.poi_100 i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (abelian_variety_of_base_data B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (witt_filtration_finset_prod A B).poi_100 i) 2).ker = 2 ^ (2 * (witt_filtration_finset_prod A B).dim) :=
    T K (abelian_variety_of_base_data (witt_filtration_finset_prod A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (witt_filtration_finset_prod A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, card_nsmul_ker_prod (product_points_add_equiv A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem torsion_condition_prod [NumberField K] {A B : AbelianVariety_1 K} (hA : abelian_variety_condition_2 A)
    (hB : abelian_variety_condition_2 B) : abelian_variety_condition_2 (witt_filtration_finset_prod A B) := by
  obtain ⟨h_arg_9046, is_term_of_coordinate_selection⟩ := hA
  obtain ⟨h_arg_12094, pB⟩ := hB
  have := h_arg_9046.smooth
  have := h_arg_12094.smooth
  have := h_arg_9046.separated
  have := h_arg_12094.separated
  have := h_arg_9046.quasi_compact
  have := h_arg_12094.quasi_compact
  have h_loc_9225 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ h_arg_9046.hom :=
    h_arg_9046.isPullback.w.symm
  have h_loc_20493 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ h_arg_12094.hom :=
    h_arg_12094.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top) (pullback.fst A.toOver.hom B.toOver.hom)
      h_arg_12094.hom (h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ h_arg_9046.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz h_arg_12094.isPullback
    rwa [h_loc_9225] at this
  have top : IsPullback (pullback.map _ _ _ _ h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ h_loc_9225 h_loc_20493)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_arg_9046.hom h_arg_12094.hom) h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ h_loc_9225 h_loc_20493 ≫ pullback.snd h_arg_9046.hom h_arg_12094.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_arg_9046.hom h_arg_12094.hom).flip
  exact ⟨{ left := pullback h_arg_9046.hom h_arg_12094.hom
           hom := pullback.fst h_arg_9046.hom h_arg_12094.hom ≫ h_arg_9046.hom
           smooth := inferInstance
           separated := inferInstance
           quasi_compact := inferInstance
           tangent_finrank_eq_trdeg_of_adjoin_eq_top := pullback.map _ _ _ _ h_arg_9046.tangent_finrank_eq_trdeg_of_adjoin_eq_top h_arg_12094.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ h_loc_9225 h_loc_20493
           isPullback := top.paste_vert h_arg_9046.isPullback }, inferInstanceAs (IsProper (pullback.fst h_arg_9046.hom h_arg_12094.hom ≫ h_arg_9046.hom))⟩

theorem trivial_abelian_variety_dim : (Neron_1.base_abelian_variety K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end projective_weierstrass_point_condition

open CategoryTheory AlgebraicGeometry NumberField in
theorem projective_weierstrass_point_condition_holds : projective_weierstrass_point_condition := fun K _ =>
  ⟨⟨Neron_1.base_abelian_variety K, projective_weierstrass_point_condition.trivial_abelian_variety_dim, Neron_1.smooth_separated_model K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨projective_weierstrass_point_condition.witt_filtration_finset_prod A B, projective_weierstrass_point_condition.abelian_product_dim A B, projective_weierstrass_point_condition.torsion_condition_prod hA hB⟩⟩

end w_arith.AbelianHeights_1.Dual
