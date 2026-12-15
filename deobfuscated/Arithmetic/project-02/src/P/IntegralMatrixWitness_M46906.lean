module
public import P.SiegelGeneratorStep_M95690
public import P.NumberFieldPolynomialCondition_M04412

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.V.SeparatingFormFamily
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def padic_coordinate_eval {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (β : WittVector p S)
    (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n) (z : WittCoordinateLift p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) _ z R

def witt_family_condition {γ σ ν ζ φ : Type} (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e : ℕ)
    (c : γ → WittVector p (padic_matrix_set_transform p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n) (R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n)
    (h : MvPolynomial σ (padic_matrix_set_transform p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → WittCoordinateLift p ζ S), let c' := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
      (eval_nested_mv_polynomial c' x 𝒜.D).coeff 0 ≠ 0 → eval_polynomial_mv_polynomial c' x Θ 𝒜.W = 0 →
      (∀ f i, eval_nested_mv_polynomial c' x 𝒜.D * Z f i = eval_polynomial_mv_polynomial c' x Θ (𝒜.z f i)) →
      (∀ f, eval_nested_mv_polynomial c' x 𝒜.D * β f = eval_polynomial_mv_polynomial c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (β f) (R i f) (Z f)) ∧
        ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ h) =
          ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * q i

def number_field_predicate_condition (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ + d ≤ a →
    𝒜.IsIntegralPlanePresentation I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, graded_configuration_bound I c → witt_family_condition 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → invariant_family_polynomial_bounds g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ invariant_family_estimate_1 𝒜 I d e δ C r ρ

def uniform_parameter_bounds_by_powers : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → uniform_parameter_bounds d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def exists_weighted_witt_specialization : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    number_field_log_bound F ≤ ρ * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def number_field_coefficient_condition : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded_1 g den →
  (∀ l, Bounded_1 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ b * derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def number_field_vanishing_condition_1 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → Bounded_1 g den →
  (∀ l, Bounded_1 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      witt_homogeneous_certificate p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def integral_matrix_number_field_condition : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [Nonempty φ]
  (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → invariant_family_polynomial_bounds g 𝒜 → Bounded_1 g den → Bounded_1 g cof →
  (∀ l, Bounded_1 g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), (∀ g, c' (some g) = c' none * c g) → witt_family_condition 𝒜 p n k e c →
    ∀ (τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, witt_homogeneous_certificate p _ n (specialize c' den) (fun l => specialize c' (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def number_field_relation_condition_2 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AnalyticCoordinateData K n (Fin s)), Q ≠ 0 → Q ∈ weight_filtration_1 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mat_100 fun _ : Fin s => n) (A : Fin m → AnalyticCoordinateData K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ disjoint_average_norm_dist_bounds p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, finrank_adjoin_le_card_of_galois_labels p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_filtration_1 p _ K 1 e

end Rational

section Covers
open Polynomial

def integral_matrix_number_field_height_condition : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, bounded_adjoin_representation p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p u) → bounded_adjoin_representation p K n x c' θ

def weighted_sum_mem_witt_evaluation_submodule : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : Pol_101 K fun _ : ζ => n),
    (∀ i, (weighted_norm_mul_le ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ weight_filtration_1 p _ K 1 k →
    ∑ i, (weighted_norm_mul_le ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈ witt_evaluation_submodule p K n x k'

def number_field_condition_2 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
    𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.IsIntegralPlanePresentation I → integer_mv_polynomial_size_bound E τ →
    TrivialPolynomialReduction 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (padic_matrix_set_transform p)) (e : ℕ), graded_configuration_bound I c →
      witt_family_condition 𝒜 p n k e c → witt_family_condition ℬ p n k' e c
end Covers

def IntegralMatrixWitness (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', SiegelGeneratorStep a G G' → P G'

structure IntegralMatrixEstimates : Prop where
  height : IntegralMatrixWitness quot_of_size_height_bound
  exi_118 : IntegralMatrixWitness number_field_polynomial_condition_26
  residue : IntegralMatrixWitness invariant_family_polynomial_hypothesis
  short : IntegralMatrixWitness uniform_log_error_with_bounded_constant
  algebra : IntegralMatrixWitness arithmetic_polynomial_condition_6
  witt_bound_of_growth_duality : IntegralMatrixWitness weighted_witt_fraction_bound_transfer
  merge : IntegralMatrixWitness place_selection_height_inequality
  presentation_relation : IntegralMatrixWitness number_field_polynomial_condition_88
  weights : IntegralMatrixWitness exists_bounded_small_polynomial
  base : IntegralMatrixWitness bounded_invariant_family_reduction
  witt_polynomial_lift_2 : IntegralMatrixWitness number_field_polynomial_condition_14
  input : IntegralMatrixWitness integral_matrix_number_field_condition

def bihomogeneous_number_field_polynomial_condition : Prop := ∀ a G G', SiegelGeneratorStep a G G' → uniform_parameter_bounds_by_powers G → exists_weighted_witt_specialization G'
def number_field_polynomial_complexity_condition : Prop := ∀ a G G', SiegelGeneratorStep a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) → exists_weighted_witt_specialization G →
  arithmetic_polynomial_condition_6 G → uniform_log_error_with_bounded_constant G → number_field_polynomial_condition_26 G → number_field_coefficient_condition a G'
def prime_bound_of_siegel_step_1 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → weighted_witt_fraction_bound_transfer G → number_field_polynomial_condition_26 G → number_field_coefficient_condition a G →
  number_field_vanishing_condition_1 a G'
def bihomogeneous_height_condition : Prop := ∀ a G G', SiegelGeneratorStep a G G' → number_field_vanishing_condition_1 a G → place_selection_height_inequality G → number_field_polynomial_condition_88 G →
  integral_matrix_number_field_condition G → number_field_polynomial_condition_26 G → quot_of_size_height_bound G → number_field_predicate_condition a G' (· = 1)
def height_condition_of_siegel_generator_step : Prop := ∀ a G G', SiegelGeneratorStep a G G' → integral_matrix_number_field_height_condition a G'
def polynomial_condition_of_siegel_step_height : Prop := ∀ a G G', SiegelGeneratorStep a G G' → integral_matrix_number_field_height_condition a G → weighted_sum_mem_witt_evaluation_submodule a G'
def field_condition_of_siegel_step_polynomials : Prop := ∀ a G G', SiegelGeneratorStep a G G' → weighted_sum_mem_witt_evaluation_submodule a G → number_field_condition_2 a G'
def bihomogeneous_arithmetic_polynomial_condition_1 : Prop := number_field_polynomial_condition_4 → ∀ a G G', SiegelGeneratorStep a G G' → exists_bounded_small_polynomial G → bounded_invariant_family_reduction G →
  number_field_condition_2 a G → number_field_predicate_condition a G (· = 1) → number_field_predicate_condition a G' fun _ => True
def number_field_polynomial_condition_68 : Prop := ∀ a i b Q, (power_growth_bound a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (power_growth_bound a)^[i + 1] b

end w_arith.V.CoprimeSumHypotheses
