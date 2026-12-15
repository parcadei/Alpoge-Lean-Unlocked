module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L} (𝒩 : SmoothSeparatedModel A R)

def left_component : 𝒩.left := 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top (genericPoint A.toOver.left)

def stalk_to_function_field {z : 𝒩.left} (h : left_component 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.stalkMap (genericPoint A.toOver.left)

def base_to_stalk_1 (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev stalk_algebra_of_spec_map (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (base_to_stalk_1 𝒩 z).hom.toAlgebra

def scheme_chart_condition : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety_1 L) (𝒩 : SmoothSeparatedModel A R) (z : 𝒩.left) (h : left_component 𝒩 ⤳ z),
      Function.Injective (stalk_to_function_field 𝒩 h).hom

def function_field_fraction_of_stalk : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety_1 L) (𝒩 : SmoothSeparatedModel A R) (z : 𝒩.left) (h : left_component 𝒩 ⤳ z)
    (x : A.coordinate_field_of_two_families), ∃ a b : 𝒩.left.presheaf.stalk z,
      (stalk_to_function_field 𝒩 h).hom b ≠ 0 ∧ x * (stalk_to_function_field 𝒩 h).hom b = (stalk_to_function_field 𝒩 h).hom a

def scheme_realization_condition : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety_1 L) (𝒩 : SmoothSeparatedModel A R)
    (z : 𝒩.left), letI := stalk_algebra_of_spec_map 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def scheme_extension_condition : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety_1 L) (𝒩 : SmoothSeparatedModel A R)
    (z : 𝒩.left) (h : left_component 𝒩 ⤳ z) (r : R),
      (stalk_to_function_field 𝒩 h).hom ((base_to_stalk_1 𝒩 z).hom r) = algebraMap L A.coordinate_field_of_two_families (algebraMap R L r)

end w_arith.AbelianHeights_1.Neron_1.dedekind_ideal_condition_2
