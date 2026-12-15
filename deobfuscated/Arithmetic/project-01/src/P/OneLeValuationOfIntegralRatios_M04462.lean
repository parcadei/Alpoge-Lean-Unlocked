import P.ResidueModelPolynomialVectorCondition_M04178
import P.IntegralValuationPresentation_M93984
import P.Bounded_M86236

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B IntermediateField
open Filter hiding map

namespace ProjectiveVarieties_1.C

section CMFieldProperties_1
variable {N p : ℕ} {L J ι : Type} [Field L] [Fintype J] [Fintype ι]

def is_prime_on_bounded_degree_products (k : ℕ) (G : J → is_polynomial_map N L) : Prop := (∃ x, WittCoordinateLift G x) ∧ ∀ a b : is_polynomial_map N L, a.totalDegree ≤ k → b.totalDegree ≤ k →
  (∀ x, WittCoordinateLift G x → eval x (a * b) = 0) → (∀ x, WittCoordinateLift G x → eval x a = 0) ∨ ∀ x, WittCoordinateLift G x → eval x b = 0

def flat_bound_of_surjective_tests (n m e : ℕ) (G : J → is_polynomial_map N L) (h : Fin N × (Fin (N - (n + 1)) → J) → is_polynomial_map N L)
    (u u' : Fin N × (Fin (N - (n + 1)) → J)) (κ : Fin (N - (n + 1)) → Fin N) : is_polynomial_map N L :=
  X u'.1 ^ (e + m * (n + 1)) * h u * row_100 G u'.2 κ ^ m -
      X u.1 ^ (e + m * (n + 1)) * h u' * row_100 G u.2 κ ^ m

def polynomial_family_degree_condition (n d m e : ℕ) (G : J → is_polynomial_map N L) : Prop := ∃ h : Fin (n + 1) → Fin N × (Fin (N - (n + 1)) → J) → is_polynomial_map N L,
  (∀ i u, (h i u).IsHomogeneous (e + m * ((N - (n + 1)) * (d - 1))) ∧
    ∀ u' κ x, WittCoordinateLift G x → eval x (flat_bound_of_surjective_tests n m e G (h i) u u' κ) = 0) ∧ ∃ (x : Fin N → L) (u : _) (w : Fin n → Fin N → L),
    WittCoordinateLift G x ∧ (∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → L, ∑ i, c i * eval x (h i u) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i u)) * w a j = 0) → c = 0

def polynomial_map_bound (Z : Set L) (c e : ℕ) (G : J → is_polynomial_map N L) : Prop := (∀ j, GeneratedFunctionAlgebra Z e (G j)) ∧ ∀ l, point_lies_in_open Z e (exists_character_of_lie_compatibility c G) (X l ^ e)

def one_le_valuation_of_integral_ratios {q m : ℕ} (τ : Fin p → L) (π : (Fin m → Fin p) → L) (Ξ : Fin p × Fin q → L) (t : Fin p → Fin p → L) :
    Option (Fin p) × (Fin m → Fin p) ⊕ Fin p × Fin q → L :=
  Sum.elim (fun u => ordered_iso_mul_inv (u.1.elim 1 τ * sum_bilinear_columns_mul_transpose π (t ∘ u.2))) fun u => ordered_iso_mul_inv (Ξ u)

def field_coordinate_relations (k : ℕ) {q c m : ℕ} (y : ι → L) (τ : Fin p → L) (π : (Fin m → Fin p) → L) (z : Fin q → L)
    (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) : Prop :=
  AuxiliaryPolynomialBounds k (fun _ : Unit => (0 : L)) (fun h => one_le_valuation_of_integral_ratios τ π (Ξ h) (t h)) (fun _ _ => 0) ∧
    AuxiliaryPolynomialBounds k y (fun h => Sum.elim (one_le_valuation_of_integral_ratios τ π (Ξ h) (t h)) fun u : Fin p × Fin q ⊕ Fin p × Fin q =>
      tuple_eval ![Ξ h (u.elim id id)] (u.elim (fun u => z u.2) fun u => (z u.2)⁻¹))
      fun h => Sum.elim (fun _ => 0) fun u => (Ξ h (u.elim id id))⁻¹

def arithmetic_tuple_condition (E k : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ q ≤ k, ∃ c ≤ k, ∃ m ≤ k, ∃ (z : Fin q → L)
  (v : Fin q → Fin p → L) (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) (π : (Fin m → Fin p) → L),
    EffectiveForm_1.IndependentTriple E τ ∧ π ≠ 0 ∧ (∀ I, bounded_family_relation k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ bounded_family_relation k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ bounded_family_relation k y (z l) ∧ EffectiveForm_1.LocalPeriodChart k τ (z l) (v l)) ∧ (∀ h, (∀ u, bounded_family_relation k y (Ξ h u)) ∧ ∀ a b, bounded_family_relation k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ field_coordinate_relations k y τ π z Ξ t

def polynomial_family_value_condition (n k : ℕ) (G : J → is_polynomial_map N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ e ≤ k, ∃ (χ : is_polynomial_map (n + 1) L)
  (a : Option (Fin (n + 1)) → is_polynomial_map N L) (f : Fin N → is_polynomial_map (n + 1) L), χ ≠ 0 ∧ GeneratedFunctionAlgebra {s | EffectiveForm_1.Val k τ s} k χ ∧
    (∀ o, (a o).IsHomogeneous e ∧ GeneratedFunctionAlgebra {s | NaturalScalarFamilyCondition k y s} k (a o)) ∧ (∀ i, GeneratedFunctionAlgebra {s | NaturalScalarFamilyCondition k y s} k (f i)) ∧
    (∀ x t, WittCoordinateLift G x → eval x (a none) ≠ 0 → (∀ o, eval x (a (some o)) = eval x (a none) * t o) →
      eval t χ = 0 ∧ ∀ i j, x i * eval t (f j) = x j * eval t (f i)) ∧
    ∃ x t i, WittCoordinateLift G x ∧ eval x (a none) ≠ 0 ∧ (∀ o, eval x (a (some o)) = eval x (a none) * t o) ∧ eval t (f i) ≠ 0

def bounded_polynomial_ideal (n c : ℕ) (B : ℝ) [NumberField L] (I : Ideal (is_polynomial_map N L)) : Prop := ∃ (L' R : Type) (_ : Field L')
  (_ : NumberField L') (_ : Algebra L L') (_ : Field R) (_ : Algebra L' R) (x : Fin N → R) (t : Fin (n + 1) → R)
  (χ : is_polynomial_map (n + 1) L), finrank ℚ L' ≤ c ∧ BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap L L'))) x ∧
    adjoin L' (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap L L') χ) = 0 ∧ χ.totalDegree ≤ c ∧
      ∀ α, Height.logHeight₁ (χ.coeff α) ≤ B

end CMFieldProperties_1

def exists_arithmetic_tuple_for_polynomial_family (D : ModularDivisibilityData) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, bounded_polynomial_map_family (D.N - (D.n + 1)) D.d e D.G) → is_prime_on_bounded_degree_products k D.G → polynomial_family_degree_condition D.n D.d D.a D.e D.G →
  polynomial_map_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, arithmetic_tuple_condition E k D.y τ ∧ polynomial_family_value_condition D.n k D.G D.y τ

def polynomial_derivation_property_1 (Q : ∀ (N n _d : ℕ) (k R J : Type) [Field k] [Field R] [Algebra k R] [Fintype J] (_ : J → is_polynomial_map N k)
    (_ : Fin N → R) (_ : Fin n → Derivation k R R), Prop) : Prop := ∀ (N n d : ℕ) (k R J : Type) [Field k] [CharZero k]
  [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J] (G : J → is_polynomial_map N k) (x : Fin N → R) (y : Fin n → R) D,
    polynomial_family_bounds n d 0 0 G → polynomial_system_point_condition G x → UniformBounds_1.OrthogonalTripotentDecomposition y D → Q N n d k R J G x D

def InvariantBoundaryPotential {N n : ℕ} {k R J : Type} [Field k] [Field R] [Algebra k R] (d : ℕ) (G : J → is_polynomial_map N k) (x : Fin N → R)
    (D : Fin n → Derivation k R R) (ρ : (Fin (N - (n + 1)) → J) → R) : Prop :=
  (∀ ι ι' κ, ρ ι * aeval x (row_100 G ι' κ) = ρ ι' * aeval x (row_100 G ι κ)) ∧ (∃ ι, ρ ι ≠ 0) ∧ ∀ (m : ℕ) (g : R),
    UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) g ↔ ∀ (O : ValuationSubring R) l ι, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      g * (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) ^ m ∈ O

def WeightedRingFiltration : Prop := polynomial_derivation_property_1 fun _ _ d _ _ _ _ _ _ _ G x D => ∃ ρ, InvariantBoundaryPotential d G x D ρ

def dedekind_field_bound_4 : Prop := polynomial_derivation_property_1 fun _ n d k R _ _ _ _ _ G _ _ => ∀ m e, 0 < m → polynomial_family_degree_condition n d m e G → GT.GeneralType_1 k R

def homogeneous_representation_of_valuation_ratios : Prop := polynomial_derivation_property_1 fun N n d k R _ _ _ _ _ G x _ => IntegralProjectiveFamily n d 0 0 (exists_nsmul_mem_lattice_span (gen G)) → ∀ (e s : ℕ) (σ : R),
  (∀ l, X l ^ e ∈ gen (exists_character_of_lie_compatibility (N - (n + 1)) G)) → (∀ (O : ValuationSubring R) l, Over k O → (∀ j, x j / x l ∈ O) →
    σ / x l ^ s ∈ O) → ∀ l, ∃ h : is_polynomial_map N k, h.IsHomogeneous (e + s) ∧ aeval x h = x l ^ e * σ

def polynomial_family_degree_of_variable_powers : Prop := val_166 fun σ m => 0 < m ∧ polynomial_derivation_property_1 fun N n d k R _ _ _ _ _ G _ _ => n ≤ σ →
  IntegralProjectiveFamily n d 0 0 (exists_nsmul_mem_lattice_span (gen G)) → GT.GeneralType_1 k R → ∀ e, (∀ l, X l ^ e ∈ gen (exists_character_of_lie_compatibility (N - (n + 1)) G)) → polynomial_family_degree_condition n d m e G

def primality_iff_polynomial_family_condition : Prop := uniform_polynomial_map_criterion fun _ _ _ _ _ _ G => ∀ c, polynomial_map_family_bound c G → ((exists_nsmul_mem_lattice_span (gen G)).IsPrime ↔ ∀ k, is_prime_on_bounded_degree_products k G)

def number_field_integrality_hypothesis_2 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring K, Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∃ (q c : ℕ) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K),
      (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧
      (∀ h (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t h j a * ∑ l, Ξ h (j, l) * (D (z l) / z l)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → ∃ h, (∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (t h ∘ I) ∈ O) ∧
        ∀ u, Ξ h u ∈ O ∧ ((∀ i, y i ∈ O) → O.valuation (z u.2) = 1 ∨ O.valuation (Ξ h u) < 1)

def ideal_norm_hypothesis : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, arithmetic_tuple_condition E k y τ

def arithmetic_tuple_iff_exists_preimage : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), arithmetic_tuple_condition E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ arithmetic_tuple_condition E k y τ

def bilinear_column_sum_valuation_condition : Prop := val_166 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K] (y : Fin T → K)
  (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin h → Fin p × Fin q → K)
  (t : Fin h → Fin p → Fin p → K) (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (eta_100 : Fin m → Fin q → K)
  (o : Option (Fin p)) (Λ : ℝ), k + p + q + h + m ≤ σ → (∀ l, z l ≠ 0) → field_coordinate_relations k y τ π z Ξ t →
  (∀ s i a, v i a = ∑ j, t s j a * ∑ l, Ξ s (j, l) * eta_100 i l) → 1 ≤ Λ → (∀ i l, w (eta_100 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * sum_bilinear_columns_mul_transpose π v) ≤ c * Λ ^ m) ∧ (IsNonarchimedean w →
      w (c * (o.elim 1 τ * sum_bilinear_columns_mul_transpose π v)) ≤ Λ ^ m ∧ (w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ b, w b < 1 → w b * Λ ≤ 1) →
        (∀ i l, w (z l) = 1 → w (eta_100 i l) ≤ 1) → w (o.elim 1 τ * sum_bilinear_columns_mul_transpose π v) ≤ 1))

def prime_spectrum_condition : Prop := ∃ E : ℕ → ℕ, Computable E ∧ val_166 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + p + finrank ℚ K ≤ σ → 0 < M → arithmetic_tuple_condition (E σ) k y τ → (uniform_polynomial_criterion M fun O => ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)

def dedekind_extension_bound_2 : Prop := ∀ (N n d p : ℕ) (ι K R J : Type) [Fintype ι] [Field K] [CharZero K] [Field R] [Fintype J]
  [Algebra (AlgebraicClosure K) R] (φ : AlgebraicClosure K →+* ℂ) (y : ι → K) (τ : Fin p → K)
  (G : J → is_polynomial_map N (AlgebraicClosure K)) (x : Fin N → R), adjoin ℚ (Set.range y) = ⊤ → (∀ j, (G j).IsHomogeneous d) →
  polynomial_system_point_condition G x → Algebra.trdeg (AlgebraicClosure K) R = n → field_tuple_condition_2 n R (algebraMap K (AlgebraicClosure K) ∘ τ) →
    ∀ᶠ k in atTop, polynomial_family_value_condition n k (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (φ ∘ algebraMap K _ ∘ y) (φ ∘ algebraMap K _ ∘ τ)

def dedekind_prime_bound : Prop := val_166 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → is_polynomial_map N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p + finrank ℚ K ≤ σ → 1 ≤ B → bounded_family_with_general_type_model n d G →
  polynomial_family_value_condition n k (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) → bounded_polynomial_ideal n c (c * B) (exists_nsmul_mem_lattice_span (gen G))

def arithmetic_divisor_condition : Prop := (∀ (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → is_polynomial_map N K),
    (∀ Z, polynomial_map_bound Z c e G → polynomial_map_bound (φ '' Z) c e (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
      polynomial_map_bound Z c e (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → polynomial_family_valuation_bound_1 c O G) ∧ val_166 fun σ e => ∀ (N c d q M : ℕ) (K : Type) [Field K] [NumberField K]
  (G : Fin q → is_polynomial_map N K), N + c + d + q ≤ σ → 0 < M → (∀ j, (G j).IsHomogeneous d) → (uniform_polynomial_criterion M fun O => polynomial_family_valuation_bound_1 c O G) →
    ∃ e' ≤ e, ∃ y : Fin e → K, polynomial_map_bound (exists_uniform_residue_bound y) c e' G ∧ uniform_polynomial_criterion M fun O => ∀ i, y i ∈ O

def dedekind_ideal_bound_2 : Prop := val_166 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → is_polynomial_map N K),
  N + d + s + finrank ℚ K ≤ σ → 0 < M → IntegralProjectiveFamily n d 0 0 (exists_nsmul_mem_lattice_span (gen G)) → bounded_family_with_general_type_model n d G →
  (uniform_polynomial_criterion M fun O => polynomial_family_valuation_bound_1 (N - (n + 1)) O G) →
    bounded_polynomial_ideal n c (c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (exists_nsmul_mem_lattice_span (gen G))

def polynomial_family_with_valuation_bounds : Prop := val_166 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (is_polynomial_map N K)), N + d ≤ σ → BirationalCase_1.PointTransferHypotheses n d S I → ∃ D ≤ c,
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin (c + 1) → is_polynomial_map N K), 0 < t ∧ (t : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)| ∧
      exists_nsmul_mem_lattice_span (gen G) = move g I ∧ IntegralProjectiveFamily n D 0 0 (move g I) ∧ bounded_family_with_general_type_model n D G ∧
        uniform_polynomial_criterion (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => polynomial_family_valuation_bound_1 (N - (n + 1)) O G

def uniform_spectrum_hypothesis (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := val_166 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d + finrank ℚ K ≤ σ → Q c N n d K S

def bounded_polynomial_ideal_of_point_transfer : Prop := uniform_spectrum_hypothesis fun c N n d K _ _ S => ∀ I : Ideal (is_polynomial_map N K), BirationalCase_1.PointTransferHypotheses n d S I →
  bounded_polynomial_ideal n c (c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S) I

def arithmetic_local_condition : Prop := uniform_spectrum_hypothesis fun c N n d K _ _ S => ∃ T : Finset (Ideal (is_polynomial_map N K)),
  (T.card : ℝ) ≤ Real.exp (c * SmoothHypersurfaces_1.EffectiveCase_1.cond_1 S) ∧ ∀ I, BirationalCase_1.PointTransferHypotheses n d S I →
    ∃ J ∈ T, BirationalCase_1.PointTransferHypotheses n d S J ∧ BirationalCase_1.Birational_1 (AlgebraicClosure K) I J

def function_field_aut_card_bound : Prop := uniform_spectrum_hypothesis fun c N n d K _ _ S => ∀ (I : Ideal (is_polynomial_map N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase_1.PointTransferHypotheses n d S I →
  BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def integral_arithmetic_bound : Prop := val_166 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), finrank ℚ K ≤ σ → 0 < M → ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ c ∧
    ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, mem_and_fixed_by_compatible_automorphisms {(M : K)⁻¹} y) → L ∈ T

def intermediate_field_family_card_bound : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)) (c : ℕ)
  (𝓛 : Finset (IntermediateField K Ω)), (∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, mem_and_fixed_by_compatible_automorphisms T y) → L ∈ 𝓛) →
  ENat.card (R ≃ₐ[Ω] R) ≤ c → (∀ W ∈ 𝓕, UniformBounds_1.extension_valuation_condition K W ∧ UniformBounds_1.GeometricReductionHypotheses K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    preserves_valuation_subring O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ)

end ProjectiveVarieties_1.C
