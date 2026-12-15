module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

def NoRatPairing_1 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def RatInjective_1 (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev BinaryPolynomial_1 : Type := ℚ[X][X]

def ev (f : BinaryPolynomial_1) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure GaloisEquivariantPlaneData (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  is_algebraic_of_is_integral_adjoin : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def GaloisEquivariantPlaneData.exists_section_derivative_matrix (P : GaloisEquivariantPlaneData K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def GaloisEquivariantPlaneData.fif_100 (P : GaloisEquivariantPlaneData K) (g : BinaryPolynomial_1) : K := aevalAeval P.x P.y g

def IndependentTriple (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def polynomial_submodule_integrality_condition (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, IndependentTriple O z

def GaloisEquivariantPlaneData.chart_fiber_condition (P : GaloisEquivariantPlaneData K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.exists_section_derivative_matrix u v ^ m

def GaloisEquivariantPlaneData.point_family_bound (P : GaloisEquivariantPlaneData K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.exists_section_derivative_matrix (u i) (v i) / (u i * v i))
end Defs

def deriv_coordinate_ratio (G : BinaryPolynomial_1) : BinaryPolynomial_1 := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def Smooth_1 (G : BinaryPolynomial_1) : Prop := ∃ p q r : BinaryPolynomial_1, p * deriv_coordinate_ratio G + q * derivative G + r * G = 1

def packing_polynomial_relation_1 (G A : BinaryPolynomial_1) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def Num_100 (f : BinaryPolynomial_1) (a : ℚ) : Prop := Smooth_1 (f - C (C a)) ∧ ∃ A₁ A₂ : BinaryPolynomial_1, packing_polynomial_relation_1 (f - C (C a)) A₁ ∧
  packing_polynomial_relation_1 (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing BinaryPolynomial_1

def ι (g : BinaryPolynomial_1) : E := algebraMap BinaryPolynomial_1 E g

def Closed_1 (f : BinaryPolynomial_1) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def dominant_after_coordinate_inversion (f : BinaryPolynomial_1) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def binary_polynomial_decomposition (f : BinaryPolynomial_1) (φ : Fin f.natDegree → BinaryPolynomial_1) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, dominant_after_coordinate_inversion f O → ι (φ i) / ι (C X) ∈ O

def binary_pairing_relation (f A : BinaryPolynomial_1) : Prop := ∀ O, dominant_after_coordinate_inversion f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def binary_polynomial_translation_condition (f : BinaryPolynomial_1) (a b : ℚ) (H : BinaryPolynomial_1) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def fueter_polya_reduction : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : GaloisEquivariantPlaneData K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, polynomial_submodule_integrality_condition O → P.chart_fiber_condition O m (φ i)) → ∃ H : BinaryPolynomial_1, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def rational_vector_condition : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def is_compatible_complex_structure : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def fueter_polya_assertion (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def fueter_polya_conjecture_4 : Prop := ∀ A : ℕ, fueter_polya_assertion A → RatInjective_1 (24 + 2 * A)

def valuation_tower_compatibility_4 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : BinaryPolynomial_1, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def multivariate_elimination_condition : Prop := ∀ R : BinaryPolynomial_1, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def SubobjectIntervalQuotient : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def infinite_rootless_specializations : Prop := ∀ R : BinaryPolynomial_1, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def fueter_polya_criterion : Prop := multivariate_elimination_condition → SubobjectIntervalQuotient → infinite_rootless_specializations

def archimedean_estimate_reduction : Prop := infinite_rootless_specializations → ∀ f : BinaryPolynomial_1, Function.Surjective (ev f) → Closed_1 f

def polynomial_system_elimination_condition : Prop := ∀ f : BinaryPolynomial_1, f.Monic → 1 ≤ f.natDegree → Closed_1 f → (∃ φ, binary_polynomial_decomposition f φ) ∨
  ∃ A : Fin 2 → BinaryPolynomial_1, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, binary_pairing_relation f (A i)

def prime_absolute_value_condition_15 : Prop := is_compatible_complex_structure → polynomial_system_elimination_condition

def wronskian_product_span_inclusion : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def jacobian_derivation_kernel_spec : Prop := ∀ f : BinaryPolynomial_1, 1 ≤ f.natDegree → Closed_1 f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (deriv_coordinate_ratio g * derivative f - derivative g * deriv_coordinate_ratio f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def linear_independence_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def linear_independence_of_prime_coefficients : Prop := wronskian_product_span_inclusion → linear_independence_condition

def polynomial_pairing_uniqueness_condition : Prop := ∀ (f φ : BinaryPolynomial_1), f.Monic → 1 ≤ f.natDegree → (∀ O, dominant_after_coordinate_inversion f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def packing_polynomial_condition_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def local_taylor_congruence : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def cantor_pairing_condition : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def fueter_polya_condition : Prop := ∀ (f : BinaryPolynomial_1) (φ : Fin f.natDegree → BinaryPolynomial_1), f.Monic → Closed_1 f → binary_polynomial_decomposition f φ →
  ¬ Function.Injective (ev f)

def fueter_polya_reduction_condition : Prop := jacobian_derivation_kernel_spec → linear_independence_condition → polynomial_pairing_uniqueness_condition → packing_polynomial_condition_5 → local_taylor_congruence → cantor_pairing_condition → fueter_polya_condition

def is_packing_polynomial : Prop := ∀ f : BinaryPolynomial_1, {a : ℚ | ¬ Smooth_1 (f - C (C a))}.Finite

def Isn_100 : Prop := ∀ G : BinaryPolynomial_1, G.Monic → Smooth_1 G → ∃ (w : ℚ[X]) (p q : BinaryPolynomial_1), w ≠ 0 ∧ p * G + q * derivative G = C w

def local_dedekind_condition : Prop := ∀ f A : BinaryPolynomial_1, f.Monic → 1 ≤ f.natDegree → binary_pairing_relation f A →
  {a : ℚ | ¬ packing_polynomial_relation_1 (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def fueter_polya_condition_10 : Prop := ∀ (f : BinaryPolynomial_1) (A : Fin 2 → BinaryPolynomial_1), f.Monic → 1 ≤ f.natDegree → Closed_1 f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, binary_pairing_relation f (A i)) → {a : ℚ | ¬ Num_100 f a}.Finite

def finite_exceptional_fibers : Prop := jacobian_derivation_kernel_spec → is_packing_polynomial → Isn_100 → local_dedekind_condition → fueter_polya_condition_10

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : GaloisEquivariantPlaneData K) (O : ValuationSubring K),
  ∃ (P' : GaloisEquivariantPlaneData (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def placewise_absolute_value_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : GaloisEquivariantPlaneData K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → IndependentTriple O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : GaloisEquivariantPlaneData K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → polynomial_submodule_integrality_condition O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : GaloisEquivariantPlaneData (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.point_family_bound O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.exists_section_derivative_matrix u v

def valued_field_tower_of_restriction : Prop := rational_vector_condition → Lift → placewise_absolute_value_bound → Frame

def polynomial_direction_condition_2 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : GaloisEquivariantPlaneData M) (O : ValuationSubring M)
  (G A : BinaryPolynomial_1), G.Monic → Smooth_1 G → packing_polynomial_relation_1 G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ IndependentTriple O P.x → P.point_family_bound O (P.fif_100 A / P.fif_100 G)

def has_independent_columns : Prop := Isn_100 → polynomial_direction_condition_2

def packing_polynomial_uniqueness_1 : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : GaloisEquivariantPlaneData M) (O : ValuationSubring M) (G A : BinaryPolynomial_1),
  G.Monic → Smooth_1 G → packing_polynomial_relation_1 G A → O ≠ ⊤ → IndependentTriple O P.x → 1 ≤ O.valuation (P.fif_100 G) → P.point_family_bound O (P.fif_100 A / P.fif_100 G)

def valuation_regular_of_quotient : Prop := Isn_100 → packing_polynomial_uniqueness_1

def packing_bound_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : GaloisEquivariantPlaneData K) (s : K) (f A₁ A₂ B : BinaryPolynomial_1) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.fif_100 f - b) = P.fif_100 f - a → Smooth_1 (f - C (C a)) →
  Smooth_1 (f - C (C b)) → packing_polynomial_relation_1 (f - C (C a)) A₁ → packing_polynomial_relation_1 (f - C (C a)) A₂ → packing_polynomial_relation_1 (f - C (C b)) B →
  ∀ O, polynomial_submodule_integrality_condition O → P.chart_fiber_condition O 3 (P.fif_100 (A₁ * A₂ * B) / ((P.fif_100 f - a) ^ 2 * (P.fif_100 f - b)))

def valuation_bound_of_frame : Prop := Isn_100 → Frame → polynomial_direction_condition_2 → packing_polynomial_uniqueness_1 → packing_bound_condition

def SeparatingFormFamily : Prop := ∀ (f : BinaryPolynomial_1) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → Smooth_1 (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : GaloisEquivariantPlaneData K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.fif_100 f - b) = P.fif_100 f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def independent_embedding_ranges : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : GaloisEquivariantPlaneData K) (x ρ : Ω)
  (U V W : BinaryPolynomial_1), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.fif_100 U / P.fif_100 W, P.fif_100 V / P.fif_100 W]

def valuation_base_change_condition : Prop := ∀ (f : BinaryPolynomial_1) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → Num_100 f a → Num_100 f b →
  ∃ H : BinaryPolynomial_1, H ≠ 0 ∧ binary_polynomial_translation_condition f a b H

def valuation_base_change_of_differential_model : Prop := fueter_polya_reduction → packing_bound_condition → SeparatingFormFamily → independent_embedding_ranges → valuation_base_change_condition

def valuation_ring_coordinates : Prop := ∀ (f G : BinaryPolynomial_1) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : BinaryPolynomial_1, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def cubic_substitution_ratio_is_cube : Prop := ∀ (R : BinaryPolynomial_1) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def valuation_level_condition : Prop := ∀ (f H : BinaryPolynomial_1) (a b : ℚ), a ≠ b → H ≠ 0 → binary_polynomial_translation_condition f a b H → ¬ Function.Bijective (ev f)

def valuation_level_of_normal_level_subgroup : Prop := infinite_rootless_specializations → valuation_ring_coordinates → cubic_substitution_ratio_is_cube → valuation_level_condition

structure ModelLiftingPrinciples : Prop where
  finite_polynomial_system_estimate : valuation_tower_compatibility_4
  polynomial_property_of_mv_polynomial : multivariate_elimination_condition
  weight_sequence_bounds : SubobjectIntervalQuotient
  fueter_polya_criterion_of_elimination : fueter_polya_criterion
  integral_subfield_property : archimedean_estimate_reduction
  prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15
  linear_independence_of_constants_field : wronskian_product_span_inclusion
  matrix_family_coordinate_derivation : jacobian_derivation_kernel_spec
  prime_independence_condition_holds_1 : linear_independence_of_prime_coefficients
  intermediate_polynomial_property_2 : polynomial_pairing_uniqueness_condition
  quotient_finrank_eq_nat_degree : packing_polynomial_condition_5
  taylor : local_taylor_congruence
  polynomial_ideal_property_3 : cantor_pairing_condition
  fueter_polya_of_jacobian_and_packing : fueter_polya_reduction_condition
  ideal_polynomial_criterion : is_packing_polynomial
  simple : Isn_100
  specialise_1 : local_dedekind_condition
  finite_exceptional_fibers_of_packing : finite_exceptional_fibers
  lift : Lift
  placewise_absolute_value_bound_holds_1 : placewise_absolute_value_bound
  frame_index_map : valued_field_tower_of_restriction
  polynomial_direction_of_matrix_independence : has_independent_columns
  subfield_valuation_property : valuation_regular_of_quotient
  valuation_bound_of_frame_holds : valuation_bound_of_frame
  cover : SeparatingFormFamily
  independent : independent_embedding_ranges
  submodule_intermediate_field_property : valuation_base_change_of_differential_model
  exists_relation_nonzero_mod_residue : valuation_ring_coordinates
  integral_extension_property_2 : cubic_substitution_ratio_is_cube
  bivariate_eval_term : valuation_level_of_normal_level_subgroup

theorem ModelLiftingPrinciples.top (h : ModelLiftingPrinciples) (L : fueter_polya_reduction) (I : rational_vector_condition) (R : is_compatible_complex_structure) : NoRatPairing_1 := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.finite_polynomial_system_estimate f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.fueter_polya_criterion_of_elimination h.polynomial_property_of_mv_polynomial h.weight_sequence_bounds
  have hc := h.integral_subfield_property hH g hb.2
  rcases h.prime_absolute_value_condition_holds_1 R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.fueter_polya_of_jacobian_and_packing h.matrix_family_coordinate_derivation (h.prime_independence_condition_holds_1 h.linear_independence_of_constants_field) h.intermediate_polynomial_property_2 h.quotient_finrank_eq_nat_degree h.taylor h.polynomial_ideal_property_3
      g φ hm hc hφ hb.1
  · have hfin := h.finite_exceptional_fibers_of_packing h.matrix_family_coordinate_derivation h.ideal_polynomial_criterion h.simple h.specialise_1 g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, h_le_7456⟩ := h.submodule_intermediate_field_property L (h.valuation_bound_of_frame_holds h.simple (h.frame_index_map I h.lift h.placewise_absolute_value_bound_holds_1)
      (h.polynomial_direction_of_matrix_independence h.simple) (h.subfield_valuation_property h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.bivariate_eval_term hH h.exists_relation_nonzero_mod_residue h.integral_extension_property_2 g H a b (Ne.symm hb'.1) h0 h_le_7456 hb

end w_arith.Deduction_1.RationalValues_1
