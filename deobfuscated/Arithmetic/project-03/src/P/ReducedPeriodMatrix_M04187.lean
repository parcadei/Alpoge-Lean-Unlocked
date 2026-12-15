import P.ExistsGeometricBoundOfGenerators_M09459
import P.DerivationEvaluationChainRule_M86687
import P.FiniteIndexData_M81242
import P.TowerConstants_M84017

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Matrix w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.translated_modular_norm
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open AbcStatement_1 (ht)
open Fintype (card)

section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}

def Med_100 {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def matrix_point_bound (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    lie_hom_of_commutator m ≤ Λ ∧ (∀ w : FinitePlace F, Med_100 x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, Med_100 x A (Γ * V) fun t => w t ≤ Real.exp Λ

def place_element_condition {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end

def vanishing_relation_or_matrix_point_bound : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, Bounded_1 (size L) (ρ i)) → Tangent_1 ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    projective_point_field_condition X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + submodule_dimension_bound_of_span a 4)
  Exceptional_1 (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ projective_point_field_condition (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ matrix_point_bound x V A (2 ^ S * Real.log X)

def abs_sum_le_card_factor_mul : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → matrix_point_bound x V A Λ → place_element_condition N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, coordinate_minor x V (a w) ≠ 0) →
    (∀ w, coordinate_minor x V (b w) ≠ 0) → adelic_height (coordinate_minor x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)

section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

def rational_coordinate_relation {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.Regular_1 (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.exists_geometric_bound_of_generators (algebraMap ℚ K ∘ c) t ϑ = ξ

def polynomial_system_parameter_condition {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.integral_parameter_condition ρ c t ϑ z ∧ ∀ I v, 𝒮.row_100 c t ϑ I ≠ 0 →
  (∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) → w (𝒮.extended_substitution c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
      w (𝒮.extended_substitution c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ

def rational_specialization_bound_1 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ h_loc_18741,
    𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_loc_18741 ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def integer_coordinate_condition (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (h_loc_18741 : E), 𝒮.Regular_1 (algebraMap ℚ E ∘ c) t₀ h_loc_18741 ∧
    𝒮.IntegralSubsetMonomials (algebraMap ℚ E ∘ c) t₀ h_loc_18741 fun b k => (z b k : E)
end

def field_element_bound_1 {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b

def equivariant_domain_map_eval_nested_polynomial : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.EquivariantDomainMap X L (y l)) → Bounded_1 (size L) P →
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c) y P)

def integral_specialization_condition_3 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 2 → 𝒢.ScaleSeparationBounds a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.Pol_100 0 (size (L + 2 * submodule_dimension_bound_of_span a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * submodule_dimension_bound_of_span a 2) * Real.log X) ∧
      𝒢.EquivariantDomainMap X (L + 3 * submodule_dimension_bound_of_span a 2) ϑ ∧ rational_coordinate_relation 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.theta_value_entry_nonvanishing ρ c e

def integral_subset_monomials_specialization : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.ArithmeticScaleConditions a X L 3 → 𝒢.ScaleSeparationBounds a X L ξ → 𝒮.Pol_100 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.EquivariantDomainMap X L ϑ →
  rational_coordinate_relation 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.Regular_1 c' t (𝒢.z.val ϑ) ∧ 𝒮.exists_geometric_bound_of_generators c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.extended_substitution c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.exists_complementary_rank_minor 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.IntegralSubsetMonomials (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.IntegralSubsetMonomials c' t (𝒢.z.val ϑ) fun b k => (z b k : F)

def integral_subset_monomials_of_coordinates : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  rational_coordinate_relation 𝒮 c t ϑ ξ → integer_coordinate_condition 𝒮 c z → 𝒮.IntegralSubsetMonomials (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)

def sequence_growth_condition (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.Pol_100 ρ g → 𝒮.theta_value_entry_nonvanishing ρ c e →
  𝒮.Regular_1 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.exists_geometric_bound_of_generators (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    Exceptional_1 (2 ^ G g) x ∨ rational_specialization_bound_1 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))

def integral_generator_condition_2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, field_element_bound_1 ((N + 2) ^ 4 * h) (D * x)

def integral_basis_condition_10 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (h_loc_18741 : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, field_element_bound_1 b (z i k)) → 𝒮.IntegralSubsetMonomials c t₀ h_loc_18741 z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, field_element_bound_1 (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.IntegralSubsetMonomials c t₀ h_loc_18741 fun p k => (z' p k : E)

def integral_extension_condition_50 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ h_loc_18741 (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_loc_18741 →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, field_element_bound_1 b (D * (q i I l k).coeff α)) → field_element_bound_1 (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.Regular_1 (algebraMap ℚ F ∘ c) t ϑ →
    polynomial_system_parameter_condition 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)

def arithmetic_integrality_property : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → rational_specialization_bound_1 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ integer_coordinate_condition 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.Regular_1 (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, polynomial_system_parameter_condition 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)

def integrality_condition_11 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.exists_geometric_bound_of_generators c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → Tangent_1 ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.IntegralSubsetMonomials c t ϑ z →
  (∀ b, polynomial_system_parameter_condition 𝒮 ρ c t ϑ (z b) Λ) → matrix_point_bound x V A Λ

def uniform_integrality_condition : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, projective_point_field_condition X (size L) (ρ i)) → Tangent_1 ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    projective_point_field_condition X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.ScaleSeparationBounds a X (L + submodule_dimension_bound_of_span a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.ArithmeticScaleConditions a X L 3 → ∀ i, 𝒢.exists_complementary_rank_minor 𝒢.D ξ (j i) = A i)

def integrality_of_absolute_value_integrality : Prop := absolute_value_integral_condition → equivariant_domain_map_eval_nested_polynomial
def integral_closure_condition : Prop := siegel_generator_iteration_bounds → (∀ a, valuation_extension_bound a (power_growth_bound a)^[729]) → absolute_value_integral_condition → pol_104 → equivariant_domain_map_eval_nested_polynomial → integral_specialization_condition_3
def has_integral_basis : Prop := Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.derivation_evaluation_chain_rule_1 → absolute_value_integral_condition → polynomial_family_hypothesis_2 → equivariant_domain_map_eval_nested_polynomial → integral_subset_monomials_specialization
def sequence_growth_of_siegel_generator_step : Prop := siegel_generator_iteration_bounds → IntegralPolynomialCoordinates.HeightTransfer_1 → IntegralPolynomialCoordinates.reduction_polynomial_relation_condition → ∀ a G G', SiegelGeneratorStep a G G' →
  number_field_integral_condition_3 a G → number_field_integral_bound_2 a G → monic_system_regular_locus_equations a G → sequence_growth_condition a G'
def is_integral_over_integers : Prop := integral_generator_condition_2 → integral_basis_condition_10 → integral_extension_condition_50 → arithmetic_integrality_property
def integral_generator_condition : Prop := absolute_value_integral_condition → integral_absolute_value_condition_4 → absolute_value_integrality_condition_2 → uniform_integrality_condition
def integrality_reduction : Prop := siegel_generator_iteration_bounds → absolute_value_integral_condition → uniform_integrality_condition → integral_specialization_condition_3 → integral_subset_monomials_specialization → integral_subset_monomials_of_coordinates →
  (∀ a, sequence_growth_condition a (power_growth_bound a)^[9 ^ 5]) → arithmetic_integrality_property → integrality_condition_11 → vanishing_relation_or_matrix_point_bound
def absolute_value_growth_of_local_condition : Prop := weighted_order_bound.Moc_101.tower_local_absolute_value_condition → abs_sum_le_card_factor_mul

end w_arith.V.number_field_polynomial_2
