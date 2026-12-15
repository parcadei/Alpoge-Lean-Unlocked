module
public import P.ExistsChartForParameterFiber_M91011
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section

universe u

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module MvPolynomial

def local_coordinate_condition (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def ideal_sheaf_condition_2 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      local_coordinate_condition (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def formal_series_relation {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

structure ProperIntegralSchemeData (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
  M : ℕ
  coord : Fin (M + 1) → X.functionField
  diagonal_generator_ne_zero_1 : ∀ i, coord i ≠ 0
  exists_chart_for_parameter_fiber : Fin (M + 1) → X.affineOpens
  mem_chart_iff_exists_polynomial : ∀ b x, x ∈ (exists_chart_for_parameter_fiber b).1 ↔ ∀ i, formal_series_relation x (coord i / coord b)
  exists_chart_mem : ∀ x, ∃ b, x ∈ (exists_chart_for_parameter_fiber b).1
  chart_relation_iff : ∀ b y, (∀ x ∈ (exists_chart_for_parameter_fiber b).1, formal_series_relation x y) ↔
    y ∈ Algebra.adjoin k (Set.range fun i => coord i / coord b)

attribute [instance] ProperIntegralSchemeData.isIntegral ProperIntegralSchemeData.isProper
  ProperIntegralSchemeData.smooth ProperIntegralSchemeData.algebra

namespace ProperIntegralSchemeData

variable {k : Type} [Field k] (V : ProperIntegralSchemeData k)

abbrev K : Type := V.X.functionField

noncomputable def const : k →+* Γ(V.X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom

structure FieldValuedPoint (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  iso : V.X.residueField pt ≃+* F
  residue_const : ∀ c : k,
    iso ((V.X.residue pt).hom (V.X.presheaf.germ ⊤ pt trivial (V.const c))) = algebraMap k F c

variable {V}

def point_relation {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F) {ι E : Type}
    [AddCommGroup E] [Module V.K E] (v : ι → E) (z : ι → F) : Prop :=
  ∃ (w : E) (a : ι → V.X.presheaf.stalk P.pt), w ≠ 0 ∧
    (∀ i, v i = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w) ∧ (∃ i, IsUnit (a i)) ∧
      ∀ i, z i = P.iso ((V.X.residue P.pt).hom (a i))

variable (V)

def top_form_regular_at (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.X.presheaf.stalk x) (a : Fin T → Fin V.dim → V.X.presheaf.stalk x),
    ω = ∑ τ, algebraMap _ V.K (c τ) • exteriorPower.ιMulti V.K V.dim
      (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (a τ i)))

def differential_divisor_condition (D : V.X.IdealSheafData) (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∀ x : V.X, ∃ b, x ∈ (V.exists_chart_for_parameter_fiber b).1 ∧ ∃ (U : V.X.affineOpens) (hx : x ∈ U.1) (h : Γ(V.X, U.1)),
    D.ideal U = Ideal.span {h} ∧
    V.top_form_regular_at x
      ((algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) * (V.coord 0 / V.coord b) ^ a) • ω)

def mem_witt_ideal_saturation [NumberField k] (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : Prop :=
  (∃ e, g.IsHomogeneous e) ∧ ∀ x ∈ D.support, ∀ b, x ∈ (V.exists_chart_for_parameter_fiber b).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

def local_projective_condition [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (y : Fin (V.M + 1) → F) (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ g, V.mem_witt_ideal_saturation D g → ∃ b, y b ≠ 0 ∧ (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
    w.valuation F (aeval (fun i => y i / y b) (g.map (algebraMap (𝓞 k) k))) < 1

noncomputable def ideal_sheaf_height [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F) : ℝ :=
  (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : V.local_projective_condition D y w),
    Real.log (Ideal.absNorm w.asIdeal)) / finrank k F

end ProperIntegralSchemeData

end w_arith.V.SchemeSetting_1
