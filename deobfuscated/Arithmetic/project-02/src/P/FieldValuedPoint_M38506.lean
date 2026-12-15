import P.Value_M64896
import P.Value_M53349

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain Corollaries_1.LogCotangent_1

structure SemiAbelianExtension (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : AbelianVariety_1 K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  witt_transform_of_linear_independent : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (specMap_1 i) ⟶ X)
  units_map_naturality : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (witt_transform_of_linear_independent (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = specMap_1 f ≫ (witt_transform_of_linear_independent i u).left
  algebra_map_injective : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (witt_transform_of_linear_independent i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (specMap_1 i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, witt_transform_of_linear_independent i u = P
  affine_chart_of_ideal_span : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace SemiAbelianExtension

variable {K : Ground_1} (G : SemiAbelianExtension K) {m : ℕ}

abbrev FieldValuedPoint : Type := Over.mk (specMap_1 (algebraMap K Algebraic_1)) ⟶ G.X

structure AffineRatioCover (m : ℕ) where
  AnalyticGroupCoordinatesAtOne : Fin m → Prop
  domain : {j // AnalyticGroupCoordinatesAtOne j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  tangent_minor_self_eq_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → value_1 P _ (ratio j l) = value_1 P _ (ratio j i) * value_1 P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (specMap_1 e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      value_1 P.left (domain j) s = p.eval₂ e fun i => value_1 P.left _ (ratio j i)

def AffineRatioCover.affine_ratio_cover_point_coordinates {G : SemiAbelianExtension K} (c : G.AffineRatioCover m) (P : G.FieldValuedPoint) (y : Fin m → Algebraic_1) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value_1 P.left _ (c.ratio j i)

noncomputable def AffineRatioCover.affine_ratio_height {G : SemiAbelianExtension K} (c : G.AffineRatioCover m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.AnalyticGroupCoordinatesAtOne o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def exists_projective_addition_model : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K), ∃ (r n : ℕ) (c : G.AffineRatioCover (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : HomogeneousCoefficientSystem ρ) (H : ω.CompleteProjectiveAdditionLaws)
    (e : Additive G.FieldValuedPoint ≃+ H.FieldValuedPoint Algebraic_1), Homogeneous_1 ρ ∧ ω.IntegralSubsetMonomials ∧ ω.Closed_1 ∧
      (∀ o, ω.Λ o = ∅ ↔ c.AnalyticGroupCoordinatesAtOne o) ∧ (∀ P y, (e (.ofMul P)).BaseChangeCompatibility y ↔ c.affine_ratio_cover_point_coordinates P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), Homogeneous_1 σ ∧
        ∀ P : G.FieldValuedPoint, Set.range P.left ⊆ X ↔ (e (.ofMul P)).power_series_evaluation_condition σ

def infinite_translate_subgroup_or_height_bound : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K), ∃ (m : ℕ) (c : G.AffineRatioCover m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : Ground_1) [NumberField F], K ≤ F →
      ∀ (P : G.FieldValuedPoint) (z : Fin m → F), c.affine_ratio_cover_point_coordinates P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.FieldValuedPoint, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.affine_ratio_height z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def subgroup_locus_finite_coset_cover : Prop :=
  ∀ (K : Ground_1) [NumberField K] (G : SemiAbelianExtension K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.FieldValuedPoint, Γ.FG → ∃ s : Finset (G.FieldValuedPoint × Subgroup G.FieldValuedPoint),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def is_dedekind_extension : Prop :=
  ∀ (K : Ground_1) (A : AbelianVariety_1 K) (t : ℕ), ∃ G : SemiAbelianExtension K, G.base = A ∧ G.t = t

end SemiAbelianExtension
end AbelianSetting_1
