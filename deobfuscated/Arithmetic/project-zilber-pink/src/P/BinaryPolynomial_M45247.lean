import P.FgAdjoinAndIsTranscendenceBasis_M10022

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open MvPolynomial

def polynomial_valuation_bound_3 {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (X : ℕ) : Prop :=
  p.Monic ∧ p.natDegree ≤ X ∧ ∀ k, ClosedProjectiveEmbedding (p.coeff k) X (2 ^ X)

def scaled_corrections_mem_valuation_subring : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), ClosedProjectiveEmbedding f D B →
  f.totalDegree ≤ D ∧ ∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B
def BinaryPolynomial_1 : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), f.totalDegree ≤ D →
  (∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B) → ClosedProjectiveEmbedding f D (((D : ℝ) + 1) ^ Fintype.card σ * B)
def finite_place_chordal_distance_properties : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) (i : σ),
  (ClosedProjectiveEmbedding f D B → ClosedProjectiveEmbedding (pderiv i f) D (2 ^ D * B)) ∧ (∀ m : ℕ, ClosedProjectiveEmbedding (X i ^ m * f) D B → ClosedProjectiveEmbedding f D B) ∧
  (f ≠ 0 → ∃ (a : ℕ) (J : MvPolynomial σ ℤ), f = X i ^ a * J ∧ ¬ X i ∣ J)
def absolute_value_condition_1 : Prop := ∀ (ρ μ : Type) [Fintype μ] (A : ρ → μ → ℤ) (B : ℕ), 1 ≤ B → (∀ i k, |A i k| ≤ B) →
  (∃ x : μ → ℚ, x ≠ 0 ∧ ∀ i, ∑ k, (A i k : ℚ) * x k = 0) →
  ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ i, ∑ k, A i k * x k = 0) ∧ ∀ k, |x k| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ)
def valuation_compatibility_5 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] (y : σ → L), AlgebraicIndependent ℚ y →
  AlgebraicIndependent ℚ (fun i => (y i)⁻¹) ∧ ∀ (G : MvPolynomial σ ℚ) (D : ℕ), (∀ i, G.degreeOf i ≤ D) ↔
    ∃ G' : MvPolynomial σ ℚ, aeval y G * (∏ i, (y i)⁻¹) ^ D = aeval (fun i => (y i)⁻¹) G'
def binary_polynomial_valuation_compatibility : Prop := ∀ (σ : Type) [Fintype σ] (P : MvPolynomial σ ℤ), P ≠ 0 → ∃ (c : σ → ℕ) (N : ℤ), N ≠ 0 ∧
  (∀ i, 1 ≤ c i ∧ c i ≤ P.totalDegree + 1) ∧
  let Q : Polynomial (MvPolynomial σ ℤ) :=
    aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) P
  Q.natDegree = P.totalDegree ∧ Q.coeff P.totalDegree = C N ∧
  ∀ (D : ℕ) (B : ℝ), ClosedProjectiveEmbedding P D B → ∀ k, ClosedProjectiveEmbedding (Q.coeff k) D (((D : ℝ) + 2) ^ D * B)

def intermediate_field_matrix_condition_4 : Prop := ∀ (A B F : Type) [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] (j : A →+* B) (φ : A →+* F),
  j.IsIntegral → RingHom.ker j ≤ RingHom.ker φ → ∃ ψ : B →+* F, ψ.comp j = φ
def integral_differential_tensor_lattice : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
  (∀ t : σ → F, ∃ φ : divisor_section_space_1 T →+* F, ∀ i, val φ (T i) = t i) ∧
  ∀ (φ : divisor_section_space_1 T →+* F) (p : Polynomial L) (x : F), p.Monic → (∀ k, p.coeff k ∈ divisor_section_space_1 T) →
    ∑ k ∈ Finset.range (p.natDegree + 1), val φ (p.coeff k) * x ^ k = 0 →
    ∃ a ∈ divisor_section_space_1 T, p.eval a = 0 ∧ val φ a = x
def binary_cubic_covariant : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ a ∈ mem_valuation_subring_of_over T, ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧ p.natDegree = finrank_adjoin_le_card_of_galois_labels T a ∧
    p.map (eval_int_mv_polynomial T) = (minpoly (matrix_submodule T) a).map (algebraMap (matrix_submodule T) L) ∧
    ∀ (D : ℕ) (B : ℝ), 1 ≤ B → finite_place_sum T a D B → ∀ k, ClosedProjectiveEmbedding (p.coeff k) ((finrank_adjoin_le_card_of_galois_labels T a - k) * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T a)
def valuation_absolute_value_bound_2 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (a ∈ matrix_submodule T → finite_place_sum T a D B → ∃ f : MvPolynomial σ ℤ, aeval T f = a ∧ ClosedProjectiveEmbedding f D B) ∧
  (∀ p : Polynomial L, p.Monic → p.eval a = 0 → (∀ k < p.natDegree, finite_place_sum T (p.coeff k) ((p.natDegree - k) * D) B) →
    finite_place_sum T a D (p.natDegree * B)) ∧
  ∀ (i : σ) (m : ℕ), a ∈ mem_valuation_subring_of_over T → finite_place_sum T (T i ^ m * a) D B → finite_place_sum T a D (finrank_adjoin_le_card_of_galois_labels T a * (2 * B) ^ finrank_adjoin_le_card_of_galois_labels T a)
def binary_polynomial_absolute_value_condition : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (finite_place_sum T a D B → ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (T i) ≤ γ) →
    O.valuation a ≤ γ ^ D) ∧
  ∀ (F k : Type) [Field F] [Field k] (φ : divisor_section_space_1 T →+* F) (e : k →+* F) (t : σ → k) (x : k),
    (∀ i, e (t i) = val φ (T i)) → e x = val φ a →
    (∀ ν : AbsoluteValue k ℝ, IsNonarchimedean ν →
      (a ∈ mem_valuation_subring_of_over T → (∀ i, ν (t i) ≤ 1) → ν x ≤ 1) ∧
      (finite_place_sum T a D B → ∀ ρ : ℝ, 1 ≤ ρ → (∀ i, ν (t i) ≤ ρ) → ν x ≤ ρ ^ D)) ∧
    (finite_place_sum T a D B → ∀ (ψ : k →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖ψ (t i)‖ ≤ ρ) → ‖ψ x‖ ≤ B * ρ ^ D)
def binary_polynomial_valuation_condition : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] (ev : divisor_section_space_1 T →+* F) (a : L) (D Y n Z : ℕ), Indep (fun j => val ev (T j)) Z →
    finite_place_sum T a D (2 ^ Y) → finrank_adjoin_le_card_of_galois_labels T a ≤ n → n * D ≤ Z → n * (Y + 1) ≤ Z → val ev a = 0 → a = 0
def absolute_value_compatibility_2 : Prop := ∀ (K L κ : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [Fintype κ] (x : κ → L), ∃ c : κ → ℕ,
  (∀ i, c i ≤ Module.finrank K (IntermediateField.adjoin K (Set.range x)) ^ 2) ∧
  IntermediateField.adjoin K {∑ i, (c i : L) * x i} = IntermediateField.adjoin K (Set.range x)
def eliminant_differential_continuity_condition : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (u : L) (D : ℕ) (B : ℝ), 1 ≤ B → finite_place_sum T u D B → finite_place_sum T (abs_val_form_le T u) (finrank_adjoin_le_card_of_galois_labels T u * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T u) ∧
  ∃ Δ : MvPolynomial σ ℤ, Δ ≠ 0 ∧ ClosedProjectiveEmbedding Δ (finrank_adjoin_le_card_of_galois_labels T u ^ 2 * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T u ^ 2) ∧
    (∃ b, finite_place_sum T b (finrank_adjoin_le_card_of_galois_labels T u ^ 2 * D) ((2 * B) ^ finrank_adjoin_le_card_of_galois_labels T u ^ 2) ∧ abs_val_form_le T u * b = aeval T Δ) ∧
    ∀ p : Polynomial (MvPolynomial σ ℤ), p.map (eval_int_mv_polynomial T) = (minpoly (matrix_submodule T) u).map (algebraMap (matrix_submodule T) L) →
      ∃ a b : Polynomial (MvPolynomial σ ℤ), a * p + b * Polynomial.derivative p = Polynomial.C Δ
def absolute_value_valuation_condition_15 : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ κ R F : Type) [Fintype σ] [Fintype κ] [CommRing R] [IsDomain R] [Field F]
  [CharZero F] [IsAlgClosed F] (T : σ → R) (x : κ → R) (p : κ → Polynomial (MvPolynomial σ ℤ)) (ev : R →+* F)
  (f : MvPolynomial (σ ⊕ κ) ℤ) (X Z : ℕ), Fintype.card κ ≤ m → 2 ≤ X → X ^ c ≤ Z → Indep (fun i => ev (T i)) Z →
  AlgebraicIndependent ℤ T → (∀ j, polynomial_valuation_bound_3 (p j) X ∧
    (p j).eval₂ (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom (x j) = 0) → ClosedProjectiveEmbedding f X (2 ^ X) →
  ev (aeval (Sum.elim T x) f) = 0 → aeval (Sum.elim T x) f = 0

def exists_projective_image_with_power_bound : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : divisor_section_space_1 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ProjectiveImageCriterion S X (X ^ C) T ξ ev N
def valuation_absolute_value_condition : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : divisor_section_space_1 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ProjectiveImageCriterion S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def valuation_comparison_condition_30 : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (κ F : Type) [Fintype κ] [Field F] [CharZero F] [IsAlgClosed F] (S : κ → F)
  (i₀ : κ) (P : ℕ), Fintype.card κ ≤ m → S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial κ ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n Y N a : ℕ) (G : Fin (n + 1) → MvPolynomial κ ℤ) (Q : MvPolynomial κ ℤ)
    (p : κ → Polynomial (MvPolynomial (Fin (n + 1)) ℤ)) (J : MvPolynomial (Fin (n + 1)) ℤ),
    n < m ∧ P ≤ Y ∧ Y ≤ P ^ C' ∧ 0 < N ∧ N ≤ 2 ^ Y ∧ (∀ j, ClosedProjectiveEmbedding (G j) Y (2 ^ Y)) ∧ ClosedProjectiveEmbedding Q Y (2 ^ Y) ∧
    Indep (fun j => aeval S (G j)) (Y ^ C) ∧ aeval S (G 0) = S i₀ * aeval S Q ∧
    ¬ X 0 ∣ J ∧ ClosedProjectiveEmbedding J Y (2 ^ Y) ∧ a ≤ Y ∧
    ∀ j, polynomial_valuation_bound_3 (p j) Y ∧ (p j).eval₂ (eval_int_mv_polynomial fun i => aeval S (G i)) (N * S j) = 0 ∧
      ∃ A B : Polynomial (MvPolynomial (Fin (n + 1)) ℤ),
        A * p j + B * Polynomial.derivative (p j) = Polynomial.C (X 0 ^ a * J)

def derivation_with_prescribed_basis_values : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ w : σ → L, ∃ δ : Derivation ℤ L L, ∀ i, δ (T i) = w i
def absolute_value_compatibility_12 : Prop := ∃ c : ℕ, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → finite_place_sum T u X (2 ^ X) → finrank_adjoin_le_card_of_galois_labels T u ≤ X →
    ClosedProjectiveEmbedding q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    finite_place_sum T (abs_val_form_le T u ^ (2 * Λ.card) * block_diagonal_sum δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)

def absolute_value_valuation_compatibility_4 : Prop := ∀ (R L : Type) [CommRing R] [Field L] (j : R →+* L) (π : R), Function.Injective j → Prime π →
  ∃ O : ValuationSubring L, Over j π O
def uniform_valuation_power_relation_condition : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (matrices_over_subring : IntermediateField (matrix_submodule T) L) (B : Finset (matrices_over_subring →ₐ[matrix_submodule T] L)),
    matrices_over_subring = IntermediateField.adjoin (matrix_submodule T) (Set.range x) → Module.finrank (matrix_submodule T) matrices_over_subring = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, finite_place_sum T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    FilteredValuationUnit T matrices_over_subring (T 0 * aeval T J) → Over (eval_int_mv_polynomial T) (X 0) O → IsSaturated_1 O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : matrices_over_subring, ψ ≠ 0 ∧ finite_place_sum T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M
def valuation_power_relation_over_basis : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (matrices_over_subring : IntermediateField (matrix_submodule T) L) [FiniteDimensional (matrix_submodule T) matrices_over_subring] (𝔪 : Ideal (mem_valuation_subring_of_over T))
    (f : matrices_over_subring) (k : ℕ), 𝔪.IsPrime → Over (eval_int_mv_polynomial T) (X 0) O → T 0 ^ k * f ∈ mem_valuation_subring_of_over T →
    (∀ ι : matrices_over_subring →ₐ[matrix_submodule T] L, (∀ (b : matrices_over_subring) (h : (b : L) ∈ mem_valuation_subring_of_over T), O.valuation (ι b) < 1 → ⟨b, h⟩ ∈ 𝔪) → ι f ∈ O) →
    ∃ (α : matrices_over_subring) (h : (α : L) ∈ mem_valuation_subring_of_over T), ⟨α, h⟩ ∉ 𝔪 ∧ (α : L) * f ∈ mem_valuation_subring_of_over T
def valuation_subring_embedding_over_basis : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O O' : ValuationSubring L) (matrices_over_subring : IntermediateField (matrix_submodule T) L) [FiniteDimensional (matrix_submodule T) matrices_over_subring],
    Over (eval_int_mv_polynomial T) (X 0) O → Over (eval_int_mv_polynomial T) (X 0) O' → ∃ ι : matrices_over_subring →ₐ[matrix_submodule T] L, ∀ a : matrices_over_subring, (a : L) ∈ O' ↔ ι a ∈ O
def even_theta_compatibility : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (a : L), Over (eval_int_mv_polynomial T) (X 0) O → a ≠ 0 →
    ∃ (e : ℕ) (k : ℤ), 1 ≤ e ∧ e ≤ finrank_adjoin_le_card_of_galois_labels T a ∧ O.valuation a ^ e = O.valuation (T 0) ^ k

end SiegelGeometry.scalar_extension_condition_1
