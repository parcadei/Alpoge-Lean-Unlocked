module
public import P.FieldValuedPoint_M66442
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter w_arith.V.SchemeSetting_1

abbrev Place_1 (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place_1
variable {F : Type} [Field F] [NumberField F]

def norm : Place_1 F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def log_residue_norm : Place_1 F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place_1 F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def height_one_prime_extension_condition {k : Type} [Field k] [NumberField k] [Algebra k F] (w : Place_1 F) (v : Place_1 k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end Place_1

def relative_discriminant_height (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def local_ring_coordinate_condition {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def local_equation_condition {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), local_ring_coordinate_condition z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure ProperIntegralVariety (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] ProperIntegralVariety.isIntegral ProperIntegralVariety.isProper ProperIntegralVariety.smooth ProperIntegralVariety.algebra

namespace ProperIntegralVariety
variable {k : Type} [Field k] (V : ProperIntegralVariety k)

abbrev K : Type := V.X.functionField

structure FieldValuedPoint (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def FieldValuedPoint.value_1 {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def is_unit_at (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ formal_series_relation x f ∧ formal_series_relation x f⁻¹

def HomogeneousVanishingPoint (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, formal_series_relation x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def plucker_coordinates (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def top_form_regular_at (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, formal_series_relation x (c a)) ∧
    (∀ a i, formal_series_relation x (z a i)) ∧ ω = ∑ a, c a • plucker_coordinates (z a)

variable (V) in
structure CartierDivisor where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, is_unit_at y (eqn x / eqn y)

namespace CartierDivisor
variable (D : V.CartierDivisor)

def regular_on_affine (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, is_unit_at x (f / D.eqn x)

def log_has_finite_support_of_finite_ne_one : Set V.X := {x | ¬ is_unit_at x (D.eqn x)}

def Wei_100 (m : ℕ) (f : V.K) : Prop := ∀ x, formal_series_relation x (f * D.eqn x ^ m)

def projective_measure_condition : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.Wei_100 m f})

def is_admissible_volume_form (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, top_form_regular_at x (f • ω) ↔ formal_series_relation x (f * D.eqn x)

def ExponentialIntegrabilityBounds : Prop := ∃ ω, D.is_admissible_volume_form ω

def vojta_conjecture_for_places : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ local_equation_condition h
end CartierDivisor

variable (V) in
def local_model : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.FieldValuedPoint F → Place_1 F → ℝ

def CartierDivisor.divisor_place_condition (D : V.CartierDivisor) (l : V.local_model) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.regular_on_affine U f ∧
    HomogeneousVanishingPoint U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F),
      P.pt ∈ U.1 → P.pt ∉ D.log_has_finite_support_of_finite_ne_one → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value_1 f))| ≤ Real.log (w.bound N')

namespace local_model
variable (l : V.local_model) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F)

def height_1 : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (Place_1 k))

def finite_place_height : ℝ := (∑ᶠ (w : Place_1 F) (_ : ∃ v ∈ S, w.height_one_prime_extension_condition v), l F P w) / finrank k F

def ideal_sheaf_height : ℝ := (∑ᶠ (w : Place_1 F) (_ : ∀ v ∈ S, ¬ w.height_one_prime_extension_condition v), min (l F P w) w.log_residue_norm) / finrank k F
end local_model

end ProperIntegralVariety
end w_arith.MonotoneChainCompleteness
