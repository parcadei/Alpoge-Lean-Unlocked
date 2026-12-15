import P.ModelLiftingPrinciples_M91906

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def chart_morphism_condition (Y : ProjectiveImageCriterion k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) : Prop :=
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.exists_chart_for_parameter_fiber b))) ∧
    Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η) ∧
  (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal

theorem scheme_condition_iff_exists_witness {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} : projective_chart_overlap_condition Y f η ↔ ∃ ι, chart_morphism_condition Y f η ι := Iff.rfl

variable (K) in
abbrev universal_witt_vectors : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

def polynomial_system_point_condition {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ x : X, η.base (universal_witt_vectors K) ⤳ x

theorem prime_complement_maps_to_unit {A : Subalgebra k K} (q : PrimeSpectrum A) (s : q.asIdeal.primeCompl) :
    IsUnit (A.val.toRingHom s) := by
  refine isUnit_iff_ne_zero.mpr fun h => s.2 ?_
  have : (s : A) = 0 := Subtype.ext h
  rw [this]
  exact q.asIdeal.zero_mem

def localization_to_field (A : Subalgebra k K) (q : PrimeSpectrum A) : Localization.AtPrime q.asIdeal →+* K :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := A.val.toRingHom) (prime_complement_maps_to_unit q)

def localization_to_field_1 : Localization.AtPrime (universal_witt_vectors K).asIdeal →+* K :=
  IsLocalization.lift (M := (universal_witt_vectors K).asIdeal.primeCompl) (g := RingHom.id K) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (by
      have h' : (s : K) = 0 := h
      simp only [h']
      exact Ideal.zero_mem _)

def stalk_to_generic_field {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : polynomial_system_point_condition η) (x : X) :
    X.presheaf.stalk x →+* K :=
  localization_to_field_1.comp ((X.presheaf.stalkSpecializes (hη x)) ≫ η.stalkMap (universal_witt_vectors K) ≫
    (Spec.stalkIso _ _).hom).hom

def ideal_sheaf_stalk {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {r | ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)), a ∈ I.ideal U ∧
    (X.presheaf.germ U.1 x hx).hom a = r}

theorem prime_retraction_algebra_map (A : Subalgebra k K) (q : PrimeSpectrum A) (a : A) :
    localization_to_field A q (algebraMap A _ a) = a :=
  IsLocalization.lift_eq _ _

end w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals
