import P.ConeConditionOfPrimeWindows_M38255
import P.ExistsIdealDetectingOpenPreimage_M16695
import P.ExistsCommonHomogeneousDenominator_M07057

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1

noncomputable section

namespace AbelianVariety_1

variable {K : Ground_1} (A : AbelianVariety_1 K)

instance is_comm_mon_obj : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def specOver_1 (f : R →ₐ[K] S) :
    Over.mk (specMap_1 (algebraMap K S)) ⟶ Over.mk (specMap_1 (algebraMap K R)) :=
  Over.homMk (specMap_1 (f : R →+* S)) (by
    simp only [Over.mk_hom, specMap_1]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem spec_over_id : specOver_1 (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [specOver_1, specMap_1]

theorem spec_over_comp (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    specOver_1 (f'.comp f) = specOver_1 f' ≫ specOver_1 f := by
  ext1
  simp [specOver_1, specMap_1, ← Spec.map_comp]
  rfl

def map_affine_weierstrass_point (f : R →ₐ[K] S) : A.FieldValuedPoint (algebraMap K R) →* A.FieldValuedPoint (algebraMap K S) where
  toFun P := specOver_1 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end AbelianVariety_1

open AbelianVariety_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {r : ℕ} (c : A.AffineRatioCover (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def polynomial_group_of_relations (wed_100 : ∀ i k, c.point_value_alg_hom k (ρ i) = 0)
    (hk : ∀ k q, c.point_value_alg_hom k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : PolynomialGroupFunctor ρ where
  WittCoordinateLift R _ _ := Additive (A.FieldValuedPoint (algebraMap K R))
  group R _ _ := inferInstance
  map f := (map_affine_weierstrass_point f).toAdditive
  map_id P := by
    change specOver_1 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [spec_over_id, Category.id_comp]
  map_map f f' P := by
    change specOver_1 f' ≫ specOver_1 f ≫ Additive.toMul P = specOver_1 (f'.comp f) ≫ Additive.toMul P
    rw [spec_over_comp, Category.assoc]
  EtaleSolution P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = value_1 P.toMul.left _ (c.ratio j i)
  AnalyticGroupCoordinatesAtOne _ := True
  smooth_coordinates_of_affine_open _ := trivial
  etale_solution_reindex_iff := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => value_1 P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.value_ratio_self hP, fun i => ?_⟩
    rw [aeval_def, ← c.point_value_eq_eval _ hP, wed_100, value_eq_affine_point_eval hP, map_zero]
  exists_etale_solution := by
    intro R _ _ j x _ hxj hρ
    have surj := c.point_value_surjective j
    let φ := (c.point_value_alg_hom j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.point_value_alg_hom j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [AbelianVariety_1.AffineRatioCover.point_value_alg_hom, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, com_102⟩ := c.cone_condition_of_prime_windows φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = value_1 P.left _ (c.ratio j i)
    rw [com_102]
    have := hφ (X i)
    simp only [AbelianVariety_1.AffineRatioCover.point_value_alg_hom, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.point_ext_of_affine_germs hP hQ fun i => (hx i).symm.trans (hy i)
  integral_scheme_condition_1 := by
    rintro R _ _ P i j x y ⟨h_loc_21592, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi h_loc_21592
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.mem_chart_iff_is_unit_ratio hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  etale_solution_map_iff := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := value_spec_map_comp hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = value_1 (specMap_1 (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := exists_ideal_detecting_open_preimage P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem abelian_coordinate_compatibility_holds : abelian_coordinate_compatibility := by
  intro K A r c
  obtain ⟨n, ρ, hh, wed_100, hk⟩ := exists_common_homogeneous_denominator c
  refine ⟨n, ρ, polynomial_group_of_relations c ρ wed_100 hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = value_1 P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = value_1 P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end AbelianSetting_1
