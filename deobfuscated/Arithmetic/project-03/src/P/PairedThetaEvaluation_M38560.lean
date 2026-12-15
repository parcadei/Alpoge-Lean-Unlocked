module
public import P.ThetaCoordinatePair_M33885
public import P.ProjectiveDifferentialForm_M39175
public import P.ContinuousDifferentialCondition_M81803

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

def paired_theta_evaluation (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (s • period_coordinate_value M τ) (t • fun c => the_102 M τ z c)

open Classical in
def theta_coordinate_expression (M : ℕ) (I : Option (Fin g) → Der_100 g M)
    (x : Der_100 g M ⊕ Der_100 g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel_1 p.1 ∧ x = paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (period_frame_value M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def derivation_coordinate_locus_1 (g M : ℕ) : Set (Der_100 g M ⊕ Der_100 g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (rank_relation_ideal g M) ∧
    (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧
      eval (fun c => x (Sum.inl c)) (rank_condition_polynomial_1 T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def scaled_frame_eq_of_paired_theta_eval_eq : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → Der_100 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel_1 τ₁ → Siegel_1 τ₂ →
      paired_theta_evaluation M τ₁ z₁ s₁ t₁ = paired_theta_evaluation M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * period_frame_value M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * period_frame_value M τ₂ z₂ I

def continuous_polynomial_family : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → Der_100 g M,
      ContinuousOn (theta_coordinate_expression M I) (derivation_coordinate_locus_1 g M)

def exists_theta_separating_polynomial_data : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
      (∃ c, the_102 M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : SeparatingPolynomialData_1 (Der_100 g M ⊕ Der_100 g M) d)
        (h : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ),
        𝒢.BoundedIntegralFrame (rank_relation_ideal g M) h ∧
        (∀ x ∈ zeroLocus ℂ (rank_relation_ideal g M), eval x h ≠ 0 → x ∈ derivation_coordinate_locus_1 g M) ∧
        eval (𝒢.exists_embedding_tensor_retraction (theta_coordinate_pair_1 M τ z₀)) 𝒢.scaled_ball_mean_le_integral ≠ 0

def rational_representation_of_continuous_root : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
        eval x B * w x = eval x A

def power_denominator_representation : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ^ k * w x = eval x A'

def zero_locus_subset_closure_of_nonvanishing : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.BoundedIntegralFrame P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧ eval x B ≠ 0}

def rank_relation_ideal_is_prime : Prop :=
  ∀ g M : ℕ, 0 < M → (rank_relation_ideal g M).IsPrime

def continuous_polynomial_approximation_1 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → period_frame_monic_theta_relation g M) →
    scaled_frame_eq_of_paired_theta_eval_eq → continuous_polynomial_family → exists_theta_separating_polynomial_data →
    rational_representation_of_continuous_root → power_denominator_representation → rank_relation_ideal_is_prime → theta_coordinate_nonvanishing_exists →
    matrix_function_bound_1 → zero_locus_subset_closure_of_nonvanishing → mv_polynomial_degree_condition_4 → theta_number_field_extension_condition

end w_arith.AbelianHeights_1
