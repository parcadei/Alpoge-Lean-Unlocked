import P.ArithmeticAction_M05916

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1

def exists_bounded_degree_map {n p r : ℕ} {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (δ : Fin p → Derivation k A A)
    (F : MvPolynomial (Fin n) A) (φ : A →ₐ[k] ℂ) : ℝ :=
  vector_family_size fun a => θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (derive_coefficients (δ a) F))

def RegularDerivation : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Finite ι] (y : ι → A)
  (D : Derivation k A A), Algebra.adjoin k (Set.range y) = ⊤ → ∃ (c : ℕ) (B : ℝ), 0 < B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ),
    1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∃ Φ : ℂ → A →ₐ[k] ℂ, Φ 0 = φ ∧ ∀ s ∈ Metric.ball (0 : ℂ) (B * R ^ c)⁻¹,
      (∀ a, HasDerivAt (fun t => Φ t a) (Φ s (D a)) s) ∧ ∀ e u, D e = e * u → φ e ≠ 0 → Φ s e ≠ 0

def vector_family_size_laws_and_bound : Prop := ∀ (p : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : Fin p → V),
  0 ≤ vector_family_size v ∧ (LinearIndependent ℂ v → 0 < vector_family_size v) ∧
  (∀ M : Matrix (Fin p) (Fin p) ℂ, vector_family_size (fun b => ∑ a, M b a • v a) = ‖M.det‖ ^ 2 * vector_family_size v) ∧
  ∀ B : ℝ, (∀ a, ‖v a‖ ≤ B) → vector_family_size v ≤ p.factorial * B ^ (2 * p)

def point_family_bound : Prop := ∀ (n d r p : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (k A : Type)
  [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (δ : Fin p → Derivation k A A) (F : MvPolynomial (Fin n) A),
  IntertwinerKernelBounds d r c θ → F.IsHomogeneous d → IsSmoothForm_1 F → (∀ (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ),
    ∑ a, v a • map (φ : A →+* ℂ) (derive_coefficients (δ a) F) ∈ tangent_1 (map (φ : A →+* ℂ) F) → v = 0) → derivation_height_condition δ (exists_bounded_degree_map θ δ F)

def bounded_degree_map_invariant_under_gl : Prop := ∀ (n d r p : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r))
  (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (δ : Fin p → Derivation k A A)
  (F : MvPolynomial (Fin n) A) (g : GL (Fin n) A), HolomorphicMatrixEstimate d r c θ → F.IsHomogeneous d → IsSmoothForm_1 F →
    exists_bounded_degree_map θ δ (subst g.val F) = exists_bounded_degree_map θ δ F

def valuation_growth_condition_10 : Prop := ∀ (n d r p : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r))
  (e : IntegralPolynomialTests n d) (l : Fin e.s), HolomorphicMatrixEstimate d r c θ → ∃ (a : ℕ) (B : ℝ), ∀ (F : GeneratedDegreeBound n) (ξ : Fin p → GeneratedDegreeBound n) (R : ℝ),
    F.IsHomogeneous d → (∀ i, (ξ i).IsHomogeneous d) → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
      vector_family_size (fun i => θ F (ξ i)) * ‖val F (e.φ l) ^ p‖ ^ 2 ≤
        B * R ^ (2 * a) * ∑ α : Fin p → bounded_family_indices n d, ‖(Matrix.of fun i j => (ξ i).coeff (α j)).det‖ ^ 2

def log_derivative_valuation_condition : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (k A ι : Type)
  [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Finite ι] (y : ι → A) (D : Derivation k A A) (e u : A)
  (G : MvPolynomial (Fin n) A), HolomorphicMatrixEstimate d r c θ → Algebra.adjoin k (Set.range y) = ⊤ → D e = e * u →
  G.IsHomogeneous d → (∀ φ : A →ₐ[k] ℂ, φ e ≠ 0 → IsSmoothForm_1 (C (φ e)⁻¹ * map (φ : A →+* ℂ) G)) →
    ∃ (a : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), φ e ≠ 0 → 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
      ‖θ (C (φ e)⁻¹ * map (φ : A →+* ℂ) G) (C (φ e)⁻¹ * map (φ : A →+* ℂ) (derive_coefficients D G - C u * G))‖ ≤ B * R ^ a

def is_derivation_stable_fg_denominator_model {k E : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} (T : Set E) (A : Subalgebra k E) (e : E)
    (D : Fin p → Derivation k E E) : Prop := A.FG ∧ e ∈ A ∧ e ≠ 0 ∧ (∀ t ∈ T, e * t ∈ A) ∧
  ∀ b, (∀ a ∈ A, D b a ∈ A) ∧ D b e / e ∈ A

def finite_log_jacobian_valuation_cover : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E) (T : Set E),
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → T.Finite →
    ∃ (q : ℕ) (A : Fin q → Subalgebra k E) (e : Fin q → E) (D : Fin q → Fin p → Derivation k E E) (z : Fin q → Fin p → E),
      (∀ ν, is_derivation_stable_fg_denominator_model T (A ν) (e ν) (D ν) ∧ (∀ i, z ν i ≠ 0) ∧ (Matrix.of fun b i => D ν b (z ν i) / z ν i).det ≠ 0) ∧
        ∀ O : ValuationSubring E, Over k O → ∃ ν, (∀ a ∈ A ν, a ∈ O) ∧
          O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1

def dedekind_ideal_condition_13 : Prop := ∀ (n d r p : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (k E : Type)
  [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (F₀ : MvPolynomial (Fin n) E), HolomorphicMatrixEstimate d r c θ → 0 < d →
  F₀.IsHomogeneous d → IsSmoothForm_1 F₀ → ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E)
    (D : Fin p → Derivation k E E) (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A)
    (F : MvPolynomial (Fin n) A), is_derivation_stable_fg_denominator_model T A' e D → A' ≤ A → e⁻¹ ∈ A → map (A.val : A →+* E) F = F₀ →
    (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) → ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧
      ∀ φ : A →ₐ[k] ℂ, exists_bounded_degree_map θ δ F φ * ‖φ M.det‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def finite_valuation_bound_condition : Prop := ∀ (n d p : ℕ) (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E]
  (F₀ : MvPolynomial (Fin n) E) (h_loc_13854 : Fin p → MvPolynomial (Fin n) E), 0 < d → F₀.IsHomogeneous d → IsSmoothForm_1 F₀ →
  (∀ (v : Fin p → E) Y, ∑ a, v a • h_loc_13854 a = arithmeticAction_1 Y F₀ → v = 0) → ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E)
    (F : MvPolynomial (Fin n) A) (ξ : Fin p → MvPolynomial (Fin n) A), T ⊆ A → map (A.val : A →+* E) F = F₀ →
    (∀ a, map (A.val : A →+* E) (ξ a) = h_loc_13854 a) → IsSmoothForm_1 F ∧ ∀ (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ),
      ∑ a, v a • map (φ : A →+* ℂ) (ξ a) ∈ tangent_1 (map (φ : A →+* ℂ) F) → v = 0

def translated_threshold_valuation_condition : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ)
  (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A) (b : J → A), 0 < p → A.FG →
  IsTranscendenceBasis k (fun i => (τ i : E)) → (∀ i j, δ i (τ j) = if i = j then 1 else 0) →
  (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) → derivation_height_condition δ W →
  (∀ j, b j ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i j,
      ∃ β, O.valuation (s * (tendsto_of_flat_valuation_transfer τ i : A) * (b j : E) ^ m) ≤ O.valuation (a j β : E) ^ m

def Core : Prop := ∀ (n d p : ℕ) (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite J]
  (τ : Fin p → E) (δ : Fin p → Derivation k E E) (F : MvPolynomial (Fin n) E) (h : J → GL (Fin n) E), 3 ≤ d → 0 < p →
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → (∀ a b, δ a (τ b) = if a = b then 1 else 0) →
  F.IsHomogeneous d → IsSmoothForm_1 F → (∀ (D : Derivation k E E) Y, derive_coefficients D F = arithmeticAction_1 Y F → D = 0) →
    ∃ (m : ℕ) (s : E), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ i,
      (∃ z : Fin p → E, O.valuation (s * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation (Matrix.of fun b a => δ a (z b) / z b).det ^ m) ∧
      ∀ j, iterated_derivative_bound O (subst (h j).val F) → ∃ α : Fin p → finite_family_count_condition n,
        O.valuation (s * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation (Matrix.of fun b a => δ a ((subst (h j).val F).coeff (α b))).det ^ m

def matrix_action_coefficient_derivation_formula : Prop := ∀ (n d p : ℕ) (k L J : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Finite J]
  (τ : Fin p → L) (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L), 3 ≤ d → 0 < p → AlgebraicIndependent k τ →
  F.IsHomogeneous d → IsSmoothForm_1 F → (∀ (D : Derivation k L L) Y, derive_coefficients D F = arithmeticAction_1 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derive_coefficients D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, iterated_derivative_bound O (subst (h j).val F) → ∃ (α : Fin p → finite_family_count_condition n) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * tendsto_of_flat_valuation_transfer τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((subst (h j).val F).coeff (α b))

def number_field_valuation_bound_3 : Prop := ∀ (n d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (F : MvPolynomial (Fin n) K) (𝒯 : Set (Set K)), 3 ≤ d → F.IsHomogeneous d → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → extension_height_condition O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin n) (AlgebraicClosure K)),
      (∀ j, ∃ I, integral_substitution_with_unit_det k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        iterated_derivative_bound O (subst (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((subst (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end SmoothHypersurfaces_1
