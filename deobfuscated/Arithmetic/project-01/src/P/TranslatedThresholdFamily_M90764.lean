import P.EvalEqZeroOfMappedThetaVanishing_M85682

noncomputable section

open MvPolynomial NumberField Topology SmoothHypersurfaces_1
open Filter hiding map

namespace ProjectiveVarieties_1

structure AdmissiblePolynomialFamily (s N n d a b : ℕ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) where
  P : ∀ (L : Type) [Field L], matrix_coordinate_polynomial s N L → Prop
  basic : ∀ (L : Type) [Field L] (F : matrix_coordinate_polynomial s N L), P L F →
    matrix_polynomial_degree_bound d F ∧ polynomial_family_bounds n d a b (exists_ratio_generators d F) ∧ ∃ I, (weighted_partial_coeff_matrix I F).det ≠ 0
  move : ∀ (L : Type) [Field L] [CharZero L] (F : matrix_coordinate_polynomial s N L) (g : GL (Fin N) L), P L F → P L (matrix_action_on_polynomial g.val F)
  field : ∀ (K L : Type) [Field K] [CharZero K] [Field L] (φ : K →+* L) (F : matrix_coordinate_polynomial s N K), P L (map φ F) ↔ P K F
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E] [IsFractionRing A E]
    (F : matrix_coordinate_polynomial s N A), matrix_polynomial_degree_bound d F → field_point_condition_3 A fun L _ φ => CharZero L → P L (map φ F) → P E (map (algebraMap A E) F)
  inj : ∀ (p : ℕ) (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (F₀ : matrix_coordinate_polynomial s N E)
    (δ₀ : Fin p → Derivation k E E), P E F₀ → (∀ (v : Fin p → E) Y, derive_matrix_polynomial (∑ i, v i • δ₀ i) F₀ = transform_matrix_polynomial Y F₀ → v = 0) →
    ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E) (F : matrix_coordinate_polynomial s N A) (δ : Fin p → Derivation k A A), A.FG → T ⊆ A →
      map (A.val : A →+* E) F = F₀ → (∀ i (x : A), (δ i x : E) = δ₀ i x) →
        ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => derivation_parameter d θ F φ (δ i)

def analytic_curve_with_prescribed_derivation : Prop := ∀ (p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), ∃ (r : ℝ) (Φ : (Fin 1 → ℂ) → A →ₐ[k] ℂ), 0 < r ∧
    Φ 0 = φ ∧ ∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) (Metric.ball 0 r) ∧
      fderiv ℂ (fun y => Φ y x) 0 (fun _ => 1) = ∑ i, v i * φ (δ i x)

def evaluation_derivative_linear_combination : Prop := ∀ (s N n d a b p : ℕ) (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (F : matrix_coordinate_polynomial s N A)
  (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), polynomial_family_bounds n d a b (exists_ratio_generators d F) → IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun y => Φ y x) U) → SmoothHomogeneousFamily n d a b U (fun y => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ y : A →+* ℂ) (exists_ratio_generators d F)) ∧
    ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) (y v : Fin p → ℂ),
      (∀ x, fderiv ℂ (fun y' => Φ y' x) y v = ∑ i, c i * Φ y (δ i x)) →
        has_deriv_at_matrix_subst d (fun y => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ y : A →+* ℂ) (exists_ratio_generators d F)) y v = ∑ i, c i • eval_eq_zero_of_aeval_eq_zero_of_indep (Φ y : A →+* ℂ) (exists_ratio_generators d (derive_matrix_polynomial (δ i) F))

def bilinear_growth_of_intertwiner_bounds : Prop := ∀ (N n d a b : ℕ) (J : Type) (c R : ℝ) (θ : reindexed_weighted_element N J) (G : (Fin 1 → ℂ) → J → GeneratedDegreeBound N),
  IntertwinerKernelBounds n d a b c θ → 0 < R → SmoothHomogeneousFamily n d a b (Metric.ball 0 R) G → c * ‖exists_rational_intertwiner_of_weight_vanishing d θ G 0 fun _ => 1‖ ^ 2 ≤ 2 / R ^ 2

def point_family_bound : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (F : matrix_coordinate_polynomial s N A), IntertwinerKernelBounds n d a b c θ →
  polynomial_family_bounds n d a b (exists_ratio_generators d F) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun i => derivation_parameter d θ F φ (δ i)) → derivation_weight_bound δ (exists_bounded_degree_map d θ δ F)

def bounded_degree_map_invariant_under_gl : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (k A : Type) [Field k] [Algebra k ℂ]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : matrix_coordinate_polynomial s N A) (g : GL (Fin N) A),
  IntertwinerKernelBounds n d a b c θ → matrix_polynomial_degree_bound d F → polynomial_family_bounds n d a b (exists_ratio_generators d F) → polynomial_family_bounds n d a b (exists_ratio_generators d (matrix_action_on_polynomial g.val F)) →
    exists_bounded_degree_map d θ δ (matrix_action_on_polynomial g.val F) = exists_bounded_degree_map d θ δ F

def valuation_growth_condition_10 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (e : IntegralPolynomialTests s N (N - (n + 1)) d),
  IntertwinerKernelBounds n d a b c θ → ∃ (u u' : ℕ) (B : ℝ), ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (δ : Fin p → Derivation k A A) (F : matrix_coordinate_polynomial s N A) (φ : A →ₐ[k] ℂ) (l : Fin e.t) (R : ℝ),
    matrix_polynomial_degree_bound d F → polynomial_family_bounds n d a b (exists_ratio_generators d F) → 1 ≤ R → (∀ α, ‖φ (F.coeff α)‖ ≤ R) →
      exists_bounded_degree_map d θ δ F φ * ‖φ (coefficient_eval_hom F (e.φ l) ^ u')‖ ^ 2 ≤
        B * R ^ (2 * u) * ∑ α : Fin p → relation_monomials s N d, ‖φ (Matrix.of fun i j => δ i (F.coeff (α j).1)).det‖ ^ 2

def log_derivative_valuation_condition : Prop := ∀ (s N n d a b : ℕ) (c : ℝ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (k A' A ι : Type) [Field k] [Algebra k ℂ]
  [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι] (y : ι → A')
  (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (F : matrix_coordinate_polynomial s N A),
  IntertwinerKernelBounds n d a b c θ → Algebra.adjoin k (Set.range y) = ⊤ → D' e = e * u →
  (∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) → polynomial_family_bounds n d a b (exists_ratio_generators d F) →
    ∃ (m : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖derivation_parameter d θ F φ D‖ ≤ B * R ^ m

def dedekind_ideal_condition_13 : Prop := ∀ (s N n d a b p : ℕ) (c : ℝ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (k E : Type) [Field k] [Algebra k ℂ]
  [Field E] [Algebra k E] (F₀ : matrix_coordinate_polynomial s N E), IntertwinerKernelBounds n d a b c θ → polynomial_family_bounds n d a b (exists_ratio_generators d F₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (F : matrix_coordinate_polynomial s N A), is_derivation_stable_fg_denominator_model T A' e D → A' ≤ A →
    e⁻¹ ∈ A → map (A.val : A →+* E) F = F₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧
        ∀ φ : A →ₐ[k] ℂ, exists_bounded_degree_map d θ δ F φ * ‖φ M.det‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def translated_threshold_valuation_condition : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ)
  (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A), 0 < p → A.FG →
  IsTranscendenceBasis k (fun i => (τ i : E)) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) → derivation_weight_bound δ W →
  (∀ j, b j ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i j,
      ∃ β, O.valuation (s * (tendsto_of_flat_valuation_transfer τ i : A) * (b j : E) ^ m) ≤ O.valuation (a j β : E) ^ m

def projective_image_principle (Q : ∀ (s N n d : ℕ), (∀ (L : Type) [Field L], matrix_coordinate_polynomial s N L → Prop) → Prop) : Prop :=
  ∀ (s N n d a b : ℕ) (c : ℝ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (𝒞 : AdmissiblePolynomialFamily s N n d a b θ), IntertwinerKernelBounds n d a b c θ → Q s N n d 𝒞.P

def Core : Prop := projective_image_principle fun s N n d P => ∀ (p : ℕ) (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E]
  [Finite J] (τ : Fin p → E) (δ : Fin p → Derivation k E E) (F : matrix_coordinate_polynomial s N E) (h : J → GL (Fin N) E), 0 < p →
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → (∀ a b, δ a (τ b) = if a = b then 1 else 0) → P E F →
  (∀ (D : Derivation k E E) Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F → D = 0) →
    ∃ (m : ℕ) (t : E), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i,
      (∃ z : Fin p → E, O.valuation (t * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation (Matrix.of fun b a => δ a (z b) / z b).det ^ m) ∧
      ∀ j, iterated_derivative_bound (N - (n + 1)) d O (matrix_action_on_polynomial (h j).val F) → ∃ α : Fin p → RelationTerm s N →₀ ℕ,
        O.valuation (t * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation (Matrix.of fun b a => δ a ((matrix_action_on_polynomial (h j).val F).coeff (α b))).det ^ m

def matrix_action_coefficient_derivation_formula : Prop := projective_image_principle fun s N n d P => ∀ (p : ℕ) (k L J : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L]
  [Finite J] (τ : Fin p → L) (F : matrix_coordinate_polynomial s N L) (h : J → GL (Fin N) L), 0 < p → AlgebraicIndependent k τ → P L F →
  (∀ (D : Derivation k L L) Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derive_matrix_polynomial D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
    ∃ (m : ℕ) (t : L), 0 < m ∧ t ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, iterated_derivative_bound (N - (n + 1)) d O (matrix_action_on_polynomial (h j).val F) →
        ∃ (α : Fin p → RelationTerm s N →₀ ℕ) (M : Matrix (Fin p) (Fin p) L), O.valuation (t * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrix_action_on_polynomial (h j).val F).coeff (α b))

def PointSubgroupData : Prop := projective_image_principle fun s N n d P => ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (F : matrix_coordinate_polynomial s N K) (𝒯 : Set (Set K)), P K F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → extension_height_condition (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (f : K) (g : GL (Fin N) (AlgebraicClosure K)), AlgebraicIndependent k τ ∧ f ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O →
        ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * tendsto_of_flat_valuation_transfer τ i * ρ ^ m ∈ O

def local_dedekind_condition : Prop := ∀ (s N d p : ℕ) (K : Type) [Field K] [CharZero K] (x : relation_monomials s N d → K) (τ : Fin p → K)
  (g : GL (Fin N) (AlgebraicClosure K)) (Q : (RelationTerm s N →₀ ℕ) → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (relation_monomials s N d) ℚ) (w : Fin p → MvPolynomial (relation_monomials s N d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) (sum_relation_monomials x))).coeff α) = 0) →
  ∃ u : MvPolynomial (relation_monomials s N d) ℚ, aeval x u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (y : relation_monomials s N d → F) (H : ℝ), Module.finrank ℚ F = r → 1 ≤ H →
    (∀ P : MvPolynomial (relation_monomials s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
    (∀ a, Pol_100 H (aeval y (w a) / aeval y u₀)) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (h : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
        ∀ α, Pol_100 (c * H ^ c) ((matrix_action_on_polynomial h.val (map (algebraMap F L) (sum_relation_monomials y))).coeff α)

def uniform_bound_of_local_polynomial_conditions : Prop := ∀ (ι : Type) [Finite ι] (Q : ℕ → ∀ (F : Type) [Field F] [NumberField F], (ι → F) → Prop),
  (∀ c c', c ≤ c' → ∀ (F : Type) [Field F] [NumberField F] y, Q c F y → Q c' F y) →
  (∀ (K : Type) [Field K] [CharZero K] (x : ι → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
    ∃ (u : MvPolynomial ι ℚ) (c : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → Q c F y) →
    ∃ c, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), Q c F y

def TranslatedThresholdFamily : Prop := projective_image_principle fun s N n d P => ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : matrix_coordinate_polynomial s N K), 0 < M → P K F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → iterated_derivative_bound (N - (n + 1)) d O F) → bounded_number_field_polynomial c M F

def chart_compatibility_of_local_smoothness : Prop := ∀ (s N n d a b : ℕ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)), weighted_element_condition n d a b θ →
  ∃ 𝒞 : AdmissiblePolynomialFamily s N n d a b θ, ∀ (L : Type) [Field L] (F : matrix_coordinate_polynomial s N L), 𝒞.P L F ↔ cone_transform_condition n d a b F

end ProjectiveVarieties_1
