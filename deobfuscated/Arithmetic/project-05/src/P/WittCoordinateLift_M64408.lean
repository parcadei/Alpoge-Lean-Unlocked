import P.ArithmeticGeometryCondition_M74193
import P.AbelianCoordinateCompatibilityHolds_M26622
import P.LocalFactorCongruence_M15162

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1 AbelianVariety_1

noncomputable section

variable {K : Ground_1} (G : SemiAbelianExtension K)

instance is_comm_mon_obj : IsCommMonObj G.X := G.comm

namespace rational_point_condition_2

abbrev WittCoordinateLift (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def map_affine_weierstrass_point (f : R →ₐ[K] S) : WittCoordinateLift G R →* WittCoordinateLift G S where
  toFun P := specOver_1 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def witt_point_hom (R : Type) [CommRing R] [Algebra K R] : WittCoordinateLift G R →* G.base.FieldValuedPoint (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem exists_common_number_field (P : G.base.FieldValuedPoint (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : WittCoordinateLift G (Localization.Away f),
      Q ≫ G.proj.hom.hom = specOver_1 (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU h_loc_2874 using G.affine_chart_of_ideal_span
  choose I hI using fun x => exists_ideal_detecting_open_preimage P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra eva_108
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ eva_108
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (specMap_1 (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((specMap_1 (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((specMap_1 (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (specMap_1 (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (specMap_1 (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        specMap_1 (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [h_loc_2874, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, specOver_1, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.AffineRatioCover (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (wed_100 : ∀ i k, c.point_value_alg_hom k (ρ i) = 0)
  (hk : ∀ k q, c.point_value_alg_hom k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def transport_additive_lift : AdditiveGroupFunctorLift (polynomial_group_of_relations c ρ wed_100 hk) G.t where
  WittCoordinateLift R _ _ := Additive (WittCoordinateLift G R)
  group R _ _ := inferInstance
  map f := (map_affine_weierstrass_point f).toAdditive
  map_id P := by
    change specOver_1 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [spec_over_id, Category.id_comp]
  map_map f f' P := by
    change specOver_1 f' ≫ specOver_1 f ≫ Additive.toMul P = specOver_1 (f'.comp f) ≫ Additive.toMul P
    rw [spec_over_comp, Category.assoc]
  proj := (witt_point_hom G _).toAdditive
  proj_map f P := by
    change (specOver_1 f ≫ Additive.toMul P) ≫ G.proj.hom.hom = specOver_1 f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  witt_transform_of_linear_independent := (G.witt_transform_of_linear_independent _).toAdditive
  map_units_compatibility {R S} _ _ _ _ f u := by
    change specOver_1 f ≫ G.witt_transform_of_linear_independent _ u = G.witt_transform_of_linear_independent _ fun j => Units.map (f : R →* S) (u j)
    have h := G.units_map_naturality (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.witt_transform_of_linear_independent i v).left = (G.witt_transform_of_linear_independent (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [specOver_1, Over.comp_left, Over.homMk_left]
    exact h.symm
  algebra_map_injective {R} _ _ _ _ h := G.algebra_map_injective (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := exists_common_number_field (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end rational_point_condition_2

open rational_point_condition_2 in
theorem rational_point_condition_holds : rational_point_condition_2 := by
  intro number_field_condition_holds_1 K _ G
  obtain ⟨m, ⟨c⟩⟩ := number_field_condition_holds_1 K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AbelianSetting_1.arithmetic_geometry_condition_11.local_factor_congruence c)
  obtain ⟨n, ρ, hh, wed_100, hk⟩ := exists_common_homogeneous_denominator c
  exact ⟨r, n, ρ, polynomial_group_of_relations c ρ wed_100 hk, transport_additive_lift G c ρ wed_100 hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end AbelianSetting_1.SemiAbelianExtension
