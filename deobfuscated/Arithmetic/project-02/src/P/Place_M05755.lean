import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import P.NormLeOneOfIntegral_M31551

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry MonObj

structure ProperIntegralVariety (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] ProperIntegralVariety.grp ProperIntegralVariety.proper ProperIntegralVariety.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : ProperIntegralVariety F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev ProperIntegralVariety.FieldPointFunctor (A : ProperIntegralVariety F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def PrescribedLocalFactors {A : ProperIntegralVariety F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.FieldPointFunctor i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.ExplicitBounds_1.torsion_conjecture.exists_algebraically_closed_lift {k M : padic_galois_group} (h : k ≤ M) :
    number_field_extension_data_1 M →* number_field_extension_data_1 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end ExplicitBounds_1.AbelianVariety_1

end

namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometrically_integral_of_dominant {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end ExplicitBounds_1.AbelianVariety_1

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.ExplicitBounds_1.torsion_conjecture.ramification_condition (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def ProperIntegralVariety.padic_embedding_condition (A : ProperIntegralVariety F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ fixing_subgroup_1 (Set.range i), torsion_conjecture.ramification_condition e 1 ψ → ∀ P : A.FieldPointFunctor i, P ^ N = 1 →
    PrescribedLocalFactors ψ P P

end

def eventual_padic_abelian_variety_condition : Prop :=
  ∀ (M : padic_galois_group) [NumberField M] (A : ProperIntegralVariety M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : rational_alg_closure →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.padic_embedding_condition (algebraMap M rational_alg_closure) e N

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : ProperIntegralVariety F} {i : F →+* Ω}

noncomputable def spectrum_endomorphism_of_fixing_element (ψ : fixing_subgroup_1 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def point_endomorphism (A : ProperIntegralVariety F) (ψ : fixing_subgroup_1 (Set.range i)) :
    A.FieldPointFunctor i →* A.FieldPointFunctor i where
  toFun P := spectrum_endomorphism_of_fixing_element ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem prescribed_local_factors_iff_image_eq (ψ : fixing_subgroup_1 (Set.range i)) {P Q : A.FieldPointFunctor i} :
    PrescribedLocalFactors ψ.1 P Q ↔ point_endomorphism A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end ExplicitBounds_1.AbelianVariety_1

end

end

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spec_map_2 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec_over_field (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spec_map_2 i)

noncomputable def induced_scheme_morphism_1 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec_over_field i' ⟶ spec_over_field i :=
  Over.homMk (spec_map_2 ψ) (by
    simp only [Over.mk_hom, spec_map_2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def variety_base_change (A : ProperIntegralVariety F) (i : F →+* R) : Type := Additive (spec_over_field i ⟶ A.X)

open MonObj in
noncomputable instance (A : ProperIntegralVariety F) (i : F →+* R) : AddCommGroup (variety_base_change A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec_over_field i ⟶ A.X)))

def variety_base_change.point_morphism_1 {A : ProperIntegralVariety F} {i : F →+* R} (P : variety_base_change A i) :
    spec_over_field i ⟶ A.X := Additive.toMul P

noncomputable def variety_base_change.point_morphism {A : ProperIntegralVariety F} {i : F →+* R} (P : variety_base_change A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.point_morphism_1.left

theorem variety_base_change.ext {A : ProperIntegralVariety F} {i : F →+* R} {P Q : variety_base_change A i}
    (h : P.point_morphism = Q.point_morphism) : P = Q :=
  Over.OverMorphism.ext (f := P.point_morphism_1) (g := Q.point_morphism_1) h

noncomputable def variety_base_change.map_abelian_variety_points (A : ProperIntegralVariety F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : variety_base_change A i →+ variety_base_change A i' where
  toFun P := Additive.ofMul (induced_scheme_morphism_1 ψ h ≫ P.point_morphism_1)
  map_zero' := MonObj.comp_one (induced_scheme_morphism_1 ψ h)
  map_add' P Q := MonObj.comp_mul (induced_scheme_morphism_1 ψ h) P.point_morphism_1 Q.point_morphism_1

noncomputable def variety_complexity (A : ProperIntegralVariety F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : padic_galois_group}

abbrev weierstrass_representation_space (A : ProperIntegralVariety K) : Type := variety_base_change A (algebraMap K rational_alg_closure)

theorem automorphism_comp_algebra_map (g : number_field_extension_data_1 K) :
    (g.1 : rational_alg_closure →+* rational_alg_closure).comp (algebraMap K rational_alg_closure) = algebraMap K rational_alg_closure :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : ProperIntegralVariety K) : DistribMulAction (number_field_extension_data_1 K) (weierstrass_representation_space A) where
  smul g P := variety_base_change.map_abelian_variety_points A (g.1 : rational_alg_closure →+* rational_alg_closure) (automorphism_comp_algebra_map g) P
  one_smul P := by
    apply variety_base_change.ext
    show spec_map_2 (RingHom.id rational_alg_closure) ≫ P.point_morphism = _
    simp [spec_map_2]
  mul_smul g h P := by
    apply variety_base_change.ext
    show spec_map_2 ((g.1 : rational_alg_closure →+* rational_alg_closure).comp (h.1 : rational_alg_closure →+* rational_alg_closure)) ≫
      P.point_morphism =
      spec_map_2 (g.1 : rational_alg_closure →+* rational_alg_closure) ≫ spec_map_2
        (h.1 : rational_alg_closure →+* rational_alg_closure) ≫ P.point_morphism
    simp [spec_map_2]
  smul_zero g := map_zero (variety_base_change.map_abelian_variety_points A _ (automorphism_comp_algebra_map g))
  smul_add g := map_add (variety_base_change.map_abelian_variety_points A _ (automorphism_comp_algebra_map g))

abbrev Place_1 (K : padic_galois_group) := HeightOneSpectrum (𝓞 K)

structure PadicClosureEmbedding (w : Place_1 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : rational_alg_closure →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : rational_alg_closure)‖ < 1

attribute [instance] PadicClosureEmbedding.prime

def place_exponent_condition (w : Place_1 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def place_degree (w : Place_1 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def prime_stabilizer_condition (w : Place_1 K) (g : number_field_extension_data_1 K) : Prop :=
  ∃ E : PadicClosureEmbedding w, is_frobenius_lift_1 E.e 1 g.1

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : padic_galois_group}
section Neron_1

open Classical in
noncomputable def sectionValue_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure AbelianExponentialMap {X : ProperIntegralVariety F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ variety_base_change X σ) : Prop where
  surj : Function.Surjective u
  integral_of_derivation_valuation_bounds : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValue_1 (u z).point_morphism V s)
      {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).point_morphism ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => sectionValue_1 (u z).point_morphism U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end Neron_1

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem spec_map_comp_1 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : spec_map_2 g ≫ spec_map_2 f = spec_map_2 (g.comp f) := by
  simp only [spec_map_2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem point_morphism_comp_structure {A : ProperIntegralVariety K} {i : K →+* R} (P : variety_base_change A i) :
    P.point_morphism ≫ A.X.hom = spec_map_2 i :=
  Over.w P.point_morphism_1

end

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : padic_galois_group}

structure LocalExpansionCoordinates (X : ProperIntegralVariety K) where
  U : X.X.left.Opens
  t : Fin (variety_complexity X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (variety_complexity X) → ℂ) →+ variety_base_change X σ, AbelianExponentialMap t u

def exists_faltings_data : Prop := ∀ (K : padic_galois_group) (X : ProperIntegralVariety K), Nonempty (LocalExpansionCoordinates X)

def faltings_coordinate_condition : Prop :=
  ∀ (K : padic_galois_group) (X : ProperIntegralVariety K) (U : X.X.left.Opens) (t : Fin (variety_complexity X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (variety_complexity X) → ℂ) →+ variety_base_change X σ), AbelianExponentialMap t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (variety_complexity X) → ℂ)) = ⊤

def card_nsmul_ker_eq_pow_twice_dim : Prop :=
  ∀ (K : padic_galois_group) (X : ProperIntegralVariety K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := variety_base_change X i) n).ker = n ^ (2 * variety_complexity X)

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField IsDedekindDomain

def nsmul_surjective_and_card_ker : Prop :=
  ∀ (K : padic_galois_group) (A : ProperIntegralVariety K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := weierstrass_representation_space A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := weierstrass_representation_space A) n).ker = n ^ (2 * variety_complexity A)

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : padic_galois_group}

theorem exists_finite_point_stabilizer_support {A : ProperIntegralVariety K} (P : weierstrass_representation_space A) :
    ∃ S : Finset rational_alg_closure, ∀ g : number_field_extension_data_1 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of rational_alg_closure)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.point_morphism x))
  have hr : Set.range P.point_morphism ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.point_morphism hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.point_morphism := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K rational_alg_closure) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact point_morphism_comp_structure P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => variety_base_change.ext ?_⟩
  show spec_map_2 (g.1 : rational_alg_closure →+* rational_alg_closure) ≫ P.point_morphism = _
  rw [← e, ← Category.assoc, spec_map_2, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of rational_alg_closure => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end ExplicitBounds_1.AbelianVariety_1

end

namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem section_value_base_change {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (spec_map_2 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, sectionValue_1 (spec_map_2 σ ≫ x) U s = σ (sectionValue_1 x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : spec_map_2 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (spec_map_2 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [sectionValue_1, sectionValue_1, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (spec_map_2 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end ExplicitBounds_1.AbelianVariety_1

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group}

theorem finite_nsmul_kernel (h : nsmul_surjective_and_card_ker) (X : ProperIntegralVariety K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := weierstrass_representation_space X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem exists_finite_fixing_set {X : ProperIntegralVariety K} {s : Set (weierstrass_representation_space X)} (hs : s.Finite) :
    ∃ S : Finset rational_alg_closure, ∀ g : number_field_extension_data_1 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : weierstrass_representation_space X => exists_finite_point_stabilizer_support P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField
variable {K : padic_galois_group}

abbrev PadicClosureEmbedding.padic_embedding_compatible {w : Place_1 K} (E : PadicClosureEmbedding w) (g : number_field_extension_data_1 K) : Prop :=
  is_frobenius_lift_1 E.e 1 g.1

end ExplicitBounds_1.AbelianVariety_1

end

end
