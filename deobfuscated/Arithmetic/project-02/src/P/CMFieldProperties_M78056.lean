import P.RegularAwayFromPoleAlgebra_M37681
import P.FieldValuedPoint_M83574

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def sharp_mordell_conjecture : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def IsFunctionField_1 : Prop := sharp_mordell_conjecture k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def joint_arithmetic_bounds : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), formsOn_1 k O

def exists_finsupp_finite_place_exponents : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def is_local_expansion {F : Type} [Field F] {C : SmoothCurve_1 F} (x : C.FieldValuedPoint) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing_1 x.exists_balanced_affine_rescaling

def CMFieldProperties_1 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F), IsFunctionField_1 F C.field ∧
  C.filtered_piece_le_homogeneous_image = joint_arithmetic_bounds F C.field ∧ rational_bivariate_degree_condition F C.field C.prime_matrix_condition_of_siegel_geometry ∧
    ∃ e : C.FieldValuedPoint ≃ exists_finsupp_finite_place_exponents F C.field, ∀ x, (e x).1.toSubring = localRing_1 x.exists_balanced_affine_rescaling

def punctured_curve_sections : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve_1 F),
  (∀ x : C.FieldValuedPoint, ∃ j, is_local_expansion x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, is_local_expansion x j) ∧
    ∀ x : C.FieldValuedPoint, ∃ U : C.X.Opens, (U : Set C.X) = {x.exists_balanced_affine_rescaling}ᶜ ∧
      ∀ j, is_local_expansion x j → (regular_away_from_pole_algebra j : Set F⸨X⸩) = j '' exists_polynomial_of_independent_ratios U

def TateNormalFormCoordinates : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.frobenius_lift_condition O ↔ residue_specialization_preserving_finrank C.field C.prime_matrix_condition_of_siegel_geometry w.1)

def bounded_integer_labels_data_nonempty : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], IsFunctionField_1 F K →
  ∃ C : SmoothCurve_1 F, Nonempty (C.field ≃ₐ[F] K)

def sharp_mordell_bound_6 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.prime_matrix_condition_of_siegel_geometry = g → is_local_expansion x j →
  C.uniform_mordell_bound_1 S → ∀ m : ℕ, 0 < m → series_algebra_height_condition m (exists_countable_compatible_extension (regular_away_from_pole_algebra j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end w_arith.SmoothCurve_1
