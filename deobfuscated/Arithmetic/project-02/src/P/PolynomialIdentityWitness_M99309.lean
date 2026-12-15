import P.PairedIntegralsEqDiagonal_M76473
import P.SlopeComparisonHypotheses_M58392

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev ProjectiveCoordinateCover (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def embedding_pair_size (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def number_field_extension_predicate_condition (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], IsFunctionField_1 F K → P F K

def bounded_presentation_principle (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def PolynomialIdentityWitness : Prop := number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : ProjectiveCoordinateCover K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : ProjectiveCoordinateCover K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : ProjectiveCoordinateCover K σ, χ.1 t = z ∧ χ.1 y ∈ V

def BoxMeasureSpace : Prop := number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : ProjectiveCoordinateCover K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def archimedean_bound_condition_3 : Prop := number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → embedding_pair_size σ m s u = embedding_pair_size σ m (s * d ^ m) t

def absolute_value_comparison_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.paired_integrals_eq_diagonal σ m s t = embedding_pair_size σ m s t

def valuation_extension_condition_2 : Prop := derivation_family_principle fun k K _ _ _ => ∀ (t : K) (m : ℕ), valuation_tuple_condition k t →
  (Function.Bijective fun s : K => s • exists_joint_modular_model k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • exists_joint_modular_model k m (D k K t)

def ProjectiveKobayashiChain : Prop := bounded_presentation_principle fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def laurent_embedding_iff_pair_size_le_one : Prop := bounded_presentation_principle fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  laurent_embedding_condition_1 m (regular_away_from_pole_algebra j) (j s * derivative F (j t) ^ m) σ ↔ embedding_pair_size σ m s t ≤ 1

def absolute_height_condition_3 : Prop := bounded_presentation_principle fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  series_approximation_condition m (regular_away_from_pole_algebra j) (j s * derivative F (j t) ^ m) v ↔ local_differential_bound_1 (s • exists_joint_modular_model F m (D F K t)) v

def nonarchimedean_bound_condition_2 : Prop := derivation_family_principle fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), AffineDedekindModel A →
  (A : Set K) ⊆ W → ∃ z ∈ A, valuation_tuple_condition k z ∧ ∀ (m : ℕ) (s : K),
    s • exists_joint_modular_model k m (D k K z) ∈ differential_tensor_span k m (W : Set K) ↔ s ∈ W

def chart_fiber_condition : Prop := bounded_presentation_principle fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def local_absolute_value_bound_1 : Prop := bounded_presentation_principle fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → regular_away_from_pole_algebra j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : regular_away_from_pole_algebra j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, character_expansion_condition m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • exists_joint_modular_model F m (D F K t) ∈ differential_tensor_span F m (W : Set K)

def global_place_condition_2 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) j, is_local_expansion x j →
  (∀ t, witt_point_condition x t ↔ (j t).order = 1) ∧
    ∀ s a, regular_at_point x.exists_balanced_affine_rescaling (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def absolute_height_hypothesis_3 : Prop := field_tower_property_1 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  exists_seq_lift_with_algebraic_extension k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' exists_seq_lift_with_algebraic_extension k φ)

def number_field_absolute_value_condition_16 : Prop := field_tower_property_1 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    regular_away_from_pole_algebra j' = exists_countable_compatible_extension (regular_away_from_pole_algebra j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def number_field_norm_condition_2 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurve_1 F) (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X), is_curve_cover p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ localRing_1 y ↔ f ∈ localRing_1 (p y)) ∧ (regular_at_point y (i f) ↔ regular_at_point (p y) f)

def archimedean_comparison_condition : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (FieldValuedPoint.exists_balanced_affine_rescaling (C := P.C)) ∧ (P.Δ.card = n ∧ P.residue_degree_eq_finrank_of_surjective = n ↔
    ∃ y : Fin n → P.C.FieldValuedPoint, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).exists_balanced_affine_rescaling)

end w_arith.SmoothCurve_1
