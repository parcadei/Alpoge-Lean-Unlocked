import P.ExistsComplexLatticeRealization_M71681
import P.StableUnderBaseChangedEndomorphism_M02850

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def specMap_1 {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def frobenius_scaling_of_pow_mem_subring (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  specMap_1 (FiniteField.frobeniusAlgHom k R ^ m)

def finite_geometric_torsion {k : Type} [CommRing k] (G : affine_group_type k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def relative_scheme_condition {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def extension_point_condition {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] field_extension_type k) : Prop :=
  Algebra.FiniteType k R ∧ exists_complex_lattice_realization k ∈ f.range ∧ ∀ y, f y ∈ finite_place_subring (exists_complex_lattice_realization k)

def Tangent_1 : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : affine_group_type k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → specMap_1 (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def polynomial_system_elimination_condition : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), relative_scheme_condition Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] field_extension_type k), IsOpenImmersion j.left ∧ extension_point_condition f

def finite_geometric_torsion_or_immersion : Prop := ∀ (k : Type) [Field k] (G : affine_group_type k) (n : ℕ), relative_scheme_condition G.X → finite_geometric_torsion G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] field_extension_type k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ extension_point_condition f

def ideal_galois_type : Prop := ∀ (k : Type) [Field k] (G : affine_group_type k) [IsCommMonObj G.X] (n : ℕ), relative_scheme_condition G.X →
  (n : k) ≠ 0 → finite_geometric_torsion G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => specMap_1 (IsScalarTower.toAlgHom k O K) ≫ P

def affine_ratio_cover_point_coordinates : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, specMap_1 σ ≫ P = specMap_1 τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def frobenius_point_factorization : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : AbelianVariety_1 k) (m : ℕ)
  (x : spec k B.coordinate_field_of_two_families ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.coordinate_field_of_two_families →ₐ[k] B.coordinate_field_of_two_families, frobenius_scaling_of_pow_mem_subring k _ m ≫ x = (specMap_1 j ≫ x) * x

def Lang_1 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : AbelianVariety_1 k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, frobenius_scaling_of_pow_mem_subring k Ω m ≫ Q = P * Q

def ResidueFieldSpecialization : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : AbelianVariety_1 k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, congruent_mod_valuation O σ τ → (specMap_1 σ ≫ Q) / (specMap_1 τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → frobenius_scaling_of_pow_mem_subring k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (specMap_1 f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, specMap_1 g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def finite_field_characteristic_condition : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : AbelianVariety_1 k), finite_geometric_torsion (.mk B.toOver) p

def bounded_polynomial_configuration : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : affine_group_type R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (stable_under_base_changed_endomorphism e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def valuation_condition_over_number_fields : Prop := ∀ (k : Type) [Field k] (T : affine_group_type k) (n : ℕ), affine_group_height_predicate T → n ≠ 0 → finite_geometric_torsion T n

def finite_geometric_torsion_of_open_immersion : Prop := ∀ (k : Type) [Field k] (G₀ G : affine_group_type k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  relative_scheme_condition G.X → IsOpenImmersion j.hom.hom.left → finite_geometric_torsion G₀ n → finite_geometric_torsion G n

def finite_geometric_torsion_over_finite_field : Prop := ∀ (k : Type) [Field k] [Finite k] (G : affine_group_type k) [IsCommMonObj G.X] (n : ℕ),
  relative_scheme_condition G.X → affine_group_height_condition G → n ≠ 0 → finite_geometric_torsion G n

def valuation_comparison_condition_3 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety_1 k)
  (𝒩 : SmoothSeparatedModel A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → RelativeSlopeMeasure 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top

def locally_quasi_finite_of_finite_point_fibers : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def valuation_extension_condition_35 : Prop := polynomial_system_elimination_condition → finite_geometric_torsion_or_immersion
def valuation_integrality_property : Prop := valuation_descent_condition → Tangent_1 → finite_geometric_torsion_or_immersion → ideal_galois_type
def local_model_condition : Prop := valuation_descent_condition → intermediate_valuation_extension_condition → frobenius_point_factorization
def lifted_basis_valuation_bound : Prop := ramification_subgroup_condition → Lift → frobenius_point_factorization → Lang_1
def index_block_hypothesis_1 : Prop := Lift → ResidueFieldSpecialization
def valuation_height_bound_2 : Prop :=
  intermediate_valuation_restriction_condition → intermediate_valuation_lifting_condition → finite_geometric_torsion_or_immersion → affine_ratio_cover_point_coordinates → Lang_1 → ResidueFieldSpecialization → finite_field_characteristic_condition
def valuation_lifting_property : Prop := bounded_polynomial_configuration → valuation_condition_over_number_fields
def valuation_comparison_condition_33 : Prop := ideal_galois_type → finite_field_characteristic_condition → valuation_condition_over_number_fields → finite_geometric_torsion_of_open_immersion → finite_geometric_torsion_over_finite_field
def valuation_descent_property : Prop := bounded_polynomial_configuration → valuation_comparison_condition_3
def local_valuation_condition : Prop := bounded_polynomial_configuration → ideal_galois_type → finite_geometric_torsion_over_finite_field → valuation_comparison_condition_3 → locally_quasi_finite_of_finite_point_fibers → height_conjecture
def valuation_model_condition_1 : Prop := bounded_polynomial_configuration → exists_unique_group_law

end w_arith.AbelianHeights_1.WeierstrassModelHeights
