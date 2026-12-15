import P.UniformArithmeticBounds_M71333
import P.ExceptionalMono_M67967

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.RelativeForm_1 (EtaleSolution height_1 matrix_vector_height_condition RelatedMatrixImages)
open AbcStatement_1 (ht)
open Fintype (card)

def extended_substitution_quotient_size_condition : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  height_polynomial_bound g₀ 𝒮.W → height_polynomial_bound g₀ 𝒮.B → height_polynomial_bound g₀ (𝒮.A l) → Quo_100 g₀ w ϑ → 𝒮.Regular_1 c t ϑ →
  Quo_100 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.extended_substitution c t ϑ (Sum.elim z 0) l)

def solution_degree_bound : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), EtaleSolution 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.exists_geometric_bound_of_generators c t ϑ = x →
  (∀ j l, 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.IntegralSubsetMonomials c t ϑ z' →
  (∀ b, 𝒮.integral_parameter_condition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.row_100 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
        w (𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
        w (𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  RelatedMatrixImages 𝓛 c₀ x A (fun b l => x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) 0) l) Λ

def solution_height_bound : Prop := IntegralPolynomialCoordinates.HeightTransfer_1 → ∀ (a : ℕ) (G G' : ℕ → ℕ), SiegelGeneratorStep a G G' →
  number_field_integral_condition_3 a G → monic_system_regular_locus_equations a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.Pol_100 ρ (G g) → 𝒮.theta_value_entry_nonvanishing ρ c e →
  𝒮.Regular_1 c (fun i => x (.inl (e i))) ϑ → 𝒮.exists_geometric_bound_of_generators c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, Bounded_1 (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ h_loc_18741,
    𝒮.indexed_polynomial_family_parameter_condition ρ c (G (G g)) z q t₀ h_loc_18741 → IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y c) →
  Exceptional_1 (2 ^ G' g) (x ∘ .inl) ∨ IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap F (AlgebraicClosure F) ∘ c)

def miller_rabin_witness_log_sq_bound : Prop := IntegralPolynomialCoordinates.reduction_polynomial_relation_condition → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded_1 M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (h_loc_18741 : S), 𝒮.indexed_polynomial_family_parameter_condition ρ c n z q t₀ h_loc_18741 ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (h_loc_18741 : E), 𝒮.indexed_polynomial_family_parameter_condition ρ (algebraMap F E ∘ c) n z q t₀ h_loc_18741 ∧
    finrank F E ≤ IntegralPolynomialCoordinates.integrality_degree_bound_2 M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ IntegralPolynomialCoordinates.integrality_degree_bound_2 M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def nat_parameter_family_value (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def real_parameter_family_value (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((nat_parameter_family_value G g m r s : ℝ) + 2) ^ 6 *
    ((IntegralPolynomialCoordinates.integrality_degree_bound_2 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def solution_count_bound : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), SiegelGeneratorStep a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  real_parameter_family_value G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |real_parameter_family_value G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def matrix_height_of_siegel_generator_step : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), SiegelGeneratorStep a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  EtaleSolution 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.Pol_100 ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.Regular_1 c t ϑ →
  𝒮.exists_geometric_bound_of_generators c t ϑ = x → Quo_100 (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.IntegralSubsetMonomials c t ϑ z' →
  (∀ b, 𝒮.integral_parameter_condition ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.row_100 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
        w (𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.row_100 c t ϑ I') ≤ w (𝒮.row_100 c t ϑ I)) →
        w (𝒮.extended_substitution c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  matrix_vector_height_condition 𝓛 c₀ x A (G' g) Λ

def ParameterFamilyControl : Prop := matrix_height_of_siegel_generator_step → solution_height_bound → miller_rabin_witness_log_sq_bound → solution_count_bound →
  w_arith.FieldPointFunctor.number_field_integrality_condition_34

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
