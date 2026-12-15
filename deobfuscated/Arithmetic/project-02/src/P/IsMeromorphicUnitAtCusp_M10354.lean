import P.ModelLiftingPrinciples_M66940
import P.ModelLiftingPrinciples_M55303
import P.PairHeightBound_M35364

noncomputable section
namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open witt_homogeneous_certificate SchemeFamilyOverRationals SmoothCurve_1.CyclicInvariantDivisor
open Genus_1 (laurent_series_condition BoundedFiltration)
open DifferentialExactness (laurent_subalgebra_condition ring_lift_compatible laurent_series_evaluation)
open LaurentSeries (derivative)
open scoped LaurentSeries

def coordinate_representation_binop {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def bounded_field_relation_1 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * coordinate_representation_binop y z q = coordinate_representation_binop y z p

def algebraic_degree_condition (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def triple_place_condition : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  algebraic_degree_condition K y k → algebraic_degree_condition K z n → algebraic_degree_condition K u n → bounded_field_relation_1 K D k y z u

def laurent_evaluation_condition_1 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  laurent_series_condition k (j y) → laurent_series_condition (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    algebraic_degree_condition K y k ∧ algebraic_degree_condition K z (k + 1)

def field_embedding_compatibility : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → algebraic_degree_condition F u n → algebraic_degree_condition F' (ψ u) n

def intermediate_integrality_condition : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def evaluation_family_condition (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, BoundedFiltration {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem exists_laurent_evaluation (h : laurent_series_evaluation) : ∃ B ev, evaluation_family_condition B ev := h

def laurent_series_condition_1 (k : ℕ) (y : ℂ⸨X⸩) : Prop := laurent_series_condition k y ∧ BoundedFiltration {a | ‖a‖ ≤ 1} y

def laurent_subalgebra_condition_1 (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), laurent_series_condition_1 k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def binary_polynomial_value_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def curve_evaluation_condition : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  evaluation_family_condition B ev → laurent_series_condition_1 k y → laurent_series_condition_1 (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = coordinate_representation_binop y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def WeightedValuationFamily : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), evaluation_family_condition B ev → laurent_series_condition_1 k y → laurent_series_condition_1 (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → laurent_subalgebra_condition_1 B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ bounded_field_relation_1 ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def bounded_pair_condition_1 (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def IsMeromorphicUnitAtCusp (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, bounded_pair_condition_1 F τ M z) ∧
  ∀ χ : ProjectiveCoordinateCover K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def number_field_extension_property_3 : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), evaluation_family_condition B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  laurent_series_condition_1 k y → laurent_series_condition_1 (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → laurent_subalgebra_condition_1 B k (Θ s * derivative ℂ (Θ τ) ^ m) → IsMeromorphicUnitAtCusp σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def strict_power_series_frobenius_lift : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → regular_away_from_pole_algebra j →ₐ[F] F) (σ : E →+* ℂ) (ι : regular_away_from_pole_algebra j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → laurent_subalgebra_condition g (regular_away_from_pole_algebra j) → laurent_embedding_bound_1 g χ (InfinitePlace.mk σ).1 ι μ →
  character_expansion_condition m χ (j s * derivative F (j τ) ^ m) → IsMeromorphicUnitAtCusp (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def curve_point_bound_2 : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → IsMeromorphicUnitAtCusp σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def curve_point_height_condition {F : Type} [Field F] [NumberField F] {C : SmoothCurve_1 F} (x : C.FieldValuedPoint) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), witt_point_condition x t →
  (∀ v, Wei_100 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → IsMeromorphicUnitAtCusp σ m M N (s v) t) →
  (∀ v, Wei_100 x T m t (s' v) (a' v) ∧ local_differential_bound_1 (s' v • exists_joint_modular_model F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def curve_genus_bound (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.MatrixSplittingConditions E n) (h : ℝ), P.C.prime_matrix_condition_of_siegel_geometry = g → P.pair_height_bound h →
    curve_point_height_condition σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def curve_section_condition : Prop := ∀ g n, 0 < g → curve_genus_bound g n

def curve_coordinate_condition_1 : Prop := ∀ n, 2 ≤ n → curve_genus_bound 0 n

def pointed_curve_estimate {E : Type} [Field E] {C : SmoothCurve_1 E} (x : C.FieldValuedPoint) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), witt_point_condition x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, Wei_100 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, bounded_pair_condition_1 E τ M z) ∧
    ∀ β : ℕ+ → Set E, InvariantBoundaryPotential β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, InvariantBoundaryPotential β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def log_derivative_valuation_condition : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve_1 E) (x : C.FieldValuedPoint) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  pointed_curve_estimate x T a b m k M N → curve_point_height_condition x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def curve_uniformity_condition : Prop := ∀ (Φ : EtaleMarkedSchemeFamily) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord → BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.DifferentialMatrixModel E) (x : φ.C.FieldValuedPoint) a b, φ.i x.exists_balanced_affine_rescaling ∉ Set.range Φ.z → rational_functions_take_values (x.1 ≫ φ.i) s a →
      rational_functions_take_values (x.1 ≫ φ.i) r b → pointed_curve_estimate x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def field_parameter_condition : Prop := WittHomogeneityHypotheses → triple_place_condition
def number_field_extension_hypothesis_3 : Prop := binary_polynomial_value_condition_1 → curve_evaluation_condition
def specialization_condition : Prop := curve_evaluation_condition → WeightedValuationFamily
def intermediate_field_bound_25 : Prop := WittHomogeneityHypotheses → triple_place_condition → laurent_evaluation_condition_1 → field_embedding_compatibility → intermediate_integrality_condition → WeightedValuationFamily → number_field_extension_property_3
def dedekind_domain_arithmetic_condition : Prop := WittHomogeneityHypotheses → ring_lift_compatible → laurent_series_evaluation → valuation_operator_compatibility.LocalGermData.chart_good_locus → number_field_extension_property_3 → strict_power_series_frobenius_lift
def number_field_descent_condition_24 : Prop := WittHomogeneityHypotheses → laurent_series_evaluation → number_field_extension_property_3 → curve_point_bound_2

theorem sharp_mordell_of_valuation_bounds (valuation_cover_family : curve_section_condition) (lines : curve_coordinate_condition_1) (bound : log_derivative_valuation_condition) (cells : curve_uniformity_condition) :
    pair_height_sharp_mordell_conjecture := by
  intro g n hyp Φ ν ν' s r k relative_function_field_iff_valuation_patch_cover hk mem_valuation_subring_of_monic
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k relative_function_field_iff_valuation_patch_cover mem_valuation_subring_of_monic
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (valuation_cover_family g n) : curve_genus_bound g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
