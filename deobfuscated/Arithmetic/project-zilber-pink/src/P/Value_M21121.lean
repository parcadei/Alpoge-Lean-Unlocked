module
public import P.RootTranslationCondition_M64109

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

structure SmoothHomogeneousPresentation (k : Type) [Field k] where
  Base : Type
  Red : Type
  AnalyticLocalSection : Type
  Func : Type
  CommonFormallyEtaleHypersurfaceChart : Type
  Frame : Type
  Coord : Type
  [integral_subring_1 : CommRing Base]
  [h_arg_10902 : CommRing Red]
  [h_arg_6994 : Algebra k Red]
  [h_arg_10031 : Fintype CommonFormallyEtaleHypersurfaceChart]
  [h_arg_3925 : Fintype Func]
  [h_arg_14273 : Fintype Coord]
  [h_arg_11536 : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  trace_congruence_successor_bound : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [eventually_filtration_succ_eq : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  vanishing_1 : ℕ
  reduced_jacobian_mem_grade : ∀ f, red (jacobian f) ∈ grade vanishing_1
  constant_zero : ℤ
  degree_growth_parameter_bound : ℤ
  zero_value : ℤ

attribute [instance] SmoothHomogeneousPresentation.integral_subring_1 SmoothHomogeneousPresentation.h_arg_10902 SmoothHomogeneousPresentation.h_arg_6994 SmoothHomogeneousPresentation.h_arg_10031
  SmoothHomogeneousPresentation.h_arg_3925 SmoothHomogeneousPresentation.h_arg_14273 SmoothHomogeneousPresentation.h_arg_11536 SmoothHomogeneousPresentation.eventually_filtration_succ_eq

variable {k : Type} [Field k]

abbrev SmoothHomogeneousPresentation.DiscreteScaleBounds (𝒮 : SmoothHomogeneousPresentation k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.CommonFormallyEtaleHypersurfaceChart)

def SmoothHomogeneousPresentation.weighted_norm_mul_le (𝒮 : SmoothHomogeneousPresentation k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.constant_zero + (𝒮.dim + 𝒮.rank) * 𝒮.degree_growth_parameter_bound +
    p * (𝒮.zero_value + 𝒮.dim * 𝒮.vanishing_1)

structure ProjectiveImageCriterion (𝒮 : SmoothHomogeneousPresentation k) (R : Type) [CommRing R] [Algebra k R] where
  polynomial_ring_eq : Type
  Lift : Type
  Total : Type
  [h_arg_9876 : CommRing polynomial_ring_eq]
  [h_arg_12666 : CommRing Lift]
  [h_arg_14059 : CommRing Total]
  [ring_of_integers_algebra : Algebra 𝒮.Base polynomial_ring_eq]
  [liftAlgebra : Algebra polynomial_ring_eq Lift]
  [h_arg_12416 : Algebra R Total]
  approximate_translations_of_small_range : ApproximateRootTranslations 𝒮.dim 𝒮.order 𝒮.trace_congruence_successor_bound 𝒮.AnalyticLocalSection polynomial_ring_eq Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  base_eq_coord_red : ∀ t, approximate_translations_of_small_range.base (algebraMap 𝒮.Base polynomial_ring_eq t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ polynomial_ring_eq
  polynomial_instance : Algebra.FormallySmooth 𝒮.Base polynomial_ring_eq
  univariate_coordinate_grading : ∀ f, ScaledCoordinateDerivations ℤ (fun i => algebraMap 𝒮.Base polynomial_ring_eq (𝒮.frame f i))
    (algebraMap 𝒮.Base polynomial_ring_eq (𝒮.jacobian f))
  binary_polynomial_map_1 : approximate_translations_of_small_range.TranslationTestFamily 𝒮.Func 𝒮.CommonFormallyEtaleHypersurfaceChart
  one_condition_of_char_two : binary_polynomial_map_1.root_translation_condition 𝒮.rank

attribute [instance] ProjectiveImageCriterion.h_arg_9876 ProjectiveImageCriterion.h_arg_12666 ProjectiveImageCriterion.h_arg_14059 ProjectiveImageCriterion.ring_of_integers_algebra
  ProjectiveImageCriterion.liftAlgebra ProjectiveImageCriterion.h_arg_12416

structure ProjectiveImageCriterion.ProjectivePresentationMap {𝒮 : SmoothHomogeneousPresentation k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : ProjectiveImageCriterion 𝒮 R) (M' : ProjectiveImageCriterion 𝒮 R')
    extends M.approximate_translations_of_small_range.RootTranslationMorphism M'.approximate_translations_of_small_range where
  on_base_algebra_map : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.polynomial_ring_eq t
  map_coord : ∀ a, map_additive_coeffs (M.coord a) = M'.coord a
  injective_1 : Function.Injective map_additive_coeffs
  compatible : M.binary_polynomial_map_1.derivation_compatible_at M'.binary_polynomial_map_1 toRootTranslationMorphism_1 1 1
  coefficient_identity_1 : matrix.det = 1

structure ProjectiveImageCriterion.GradedScalingLift {𝒮 : SmoothHomogeneousPresentation k} {R : Type} [CommRing R] [Algebra k R] (M : ProjectiveImageCriterion 𝒮 R)
    (Γ : M.approximate_translations_of_small_range.CompatibleDegreeFamilies) (t : kˣ) extends M.approximate_translations_of_small_range.RootTranslationMorphism_1 M.approximate_translations_of_small_range where
  auxiliary_polynomial_8 : 𝒮.Red →ₐ[k] 𝒮.Red
  smul_on_grade : ∀ d, ∀ a ∈ 𝒮.grade d, auxiliary_polynomial_8 a = (t : k) ^ d • a
  map_coord : ∀ a, map_additive_coeffs (M.coord a) = M.coord (auxiliary_polynomial_8 a)
  polynomial_identity_12 : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.approximate_translations_of_small_range.red v) = algebraMap k R ((t : k) ^ d) • M.approximate_translations_of_small_range.red v
  compatible : M.binary_polynomial_map_1.derivation_compatible_at M.binary_polynomial_map_1 toRootTranslationMorphism_1 (algebraMap k R (t ^ 𝒮.constant_zero))
    (algebraMap k R (t ^ 𝒮.degree_growth_parameter_bound))
  coefficient_identity_1 : matrix.det = algebraMap k R (t ^ 𝒮.zero_value)

structure PolynomialReconstructionConditions (𝒮 : SmoothHomogeneousPresentation k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [h_arg_10232 : CommRing Gen]
  [h_arg_12966 : Nontrivial Gen]
  [h_arg_4614 : Algebra k Gen]
  [integral_places_subring : ∀ a, CommRing (Loc a)]
  [h_arg_2730 : ∀ a, Algebra k (Loc a)]
  gen : ProjectiveImageCriterion 𝒮 Gen
  loc : ∀ a, ProjectiveImageCriterion 𝒮 (Loc a)
  res : ∀ a, (loc a).ProjectivePresentationMap gen
  generator_indices_eq : Function.Injective gen.coord
  exists_ltwo_coordinate : ∀ z : Gen, (∀ a, ∃ w, (res a).map_additive_coeffs w = z) → ∃ w, gen.coord w = z
  jacobian_coord_is_unit : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).binary_polynomial_map_1.MatrixSplittingConditions
  augmented_atlas_filtration : gen.approximate_translations_of_small_range.CompatibleDegreeFamilies
  map_frame_mem_one : ∀ f i, algebraMap _ gen.polynomial_ring_eq (𝒮.frame f i) ∈ augmented_atlas_filtration.graded_pieces 1
  unit_action : ∀ t, gen.GradedScalingLift augmented_atlas_filtration t

attribute [instance] PolynomialReconstructionConditions.h_arg_10232 PolynomialReconstructionConditions.h_arg_12966 PolynomialReconstructionConditions.h_arg_4614 PolynomialReconstructionConditions.integral_places_subring
  PolynomialReconstructionConditions.h_arg_2730

namespace PolynomialReconstructionConditions

variable {𝒮 : SmoothHomogeneousPresentation k} (𝒜 : PolynomialReconstructionConditions 𝒮) {A : Type} [CommRing A]

def field_coordinate_relations (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def Regular_1 (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).approximate_translations_of_small_range.exists_chart_for_parameter_fiber (𝒜.loc a).approximate_translations_of_small_range.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).binary_polynomial_map_1.specialization_at_marked_point y
      ((𝒜.loc a).approximate_translations_of_small_range.translation_linear_map ((𝒜.loc a).binary_polynomial_map_1.func (β b)))

end PolynomialReconstructionConditions

noncomputable def SmoothHomogeneousPresentation.value_1 (𝒮 : SmoothHomogeneousPresentation k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure PolynomialReconstructionConditions.Wei_100 {𝒮 : SmoothHomogeneousPresentation k} (𝒜 : PolynomialReconstructionConditions 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.weighted_norm_mul_le p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.field_coordinate_relations x →
    FrobeniusDerivation p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value_1 x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value_1 x δ f' (P f')

def exists_nonvanishing_frame_polynomials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮), ∃ P : 𝒮.DiscreteScaleBounds → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.Wei_100 p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular_1 x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def exists_nonvanishing_weighted_frame_polynomials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : SmoothHomogeneousPresentation k)
    (𝒜 : PolynomialReconstructionConditions 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.Regular_1 (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.Wei_100 p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end w_arith.AbelianHeights_1.valuation_level_condition
