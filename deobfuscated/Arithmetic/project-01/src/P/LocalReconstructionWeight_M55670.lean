module
public import P.UniformWeightedNonvanishing_M24331
public import P.JacobianPowMulMemIdealOfVanishing_M51566
public import P.AffineRatioCover_M61271
public import P.FgAdjoinAndIsTranscendenceBasis_M03602
public import P.ExistsSectionDerivativeMatrix_M93135
public import P.AuxiliaryRelationPolynomial_M00268
public import P.AffineChartOfDegreeGrowth_M98793

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

def jacobian_power_ideal_membership_bound (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s : ℕ), V.jacobian_level_condition s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def polynomial_relation_condition_112 : Prop :=
  jacobian_pow_mul_mem_ideal_of_vanishing → ∀ G : ℕ → ℕ, w_arith.number_field_absolute_value_condition_33.exists_derivation_adjustment_for_square_bounds G →
    jacobian_power_ideal_membership_bound (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def polynomial_parameter_condition_5 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (s k : ℕ), V.jacobian_level_condition s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2), A ∈ weight_filtration_1 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_filtration_1 p _ _ 1 (k₁ s k)) ∧
        V.quadratic_polynomial_atlas p ^ T s k * A = ∑ i, ∑ j, B i j * (V.witt_constraint_polynomials p i).coeff j

def bounded_polynomial_family_4 : Prop :=
  ∀ T C : ℕ → ℕ, jacobian_power_ideal_membership_bound T C →
    polynomial_parameter_condition_5 (iterated_degree_bound_of_nat_map T) (two_function_iteration_bound T C)
      (fun _ _ => 0)

def polynomial_index_bound_condition (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι) (N k n : ℕ),
    V.jacobian_level_condition N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
          P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧ P ∈ weight_filtration_1 p _ _ τ γ ∧
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X u) * R)) →
      derivation_finset_prod (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def threshold_index (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def iterated_parameter_bound_1 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (threshold_index T k₁ N) + 1) * (n + 1) + 1

def reconstruction_degree_bound_1 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (threshold_index T k₁ N) (iterated_parameter_bound_1 C₀ T k₁ N n) + iterated_parameter_bound_1 C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (threshold_index T k₁ N) + 2 * N + 2

def combined_threshold_bound (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (reconstruction_degree_bound_1 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def polynomial_degree_condition_83 : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    polynomial_bound_condition B → polynomial_parameter_condition_5 T k₁ p₀ → uniform_weighted_nonvanishing C₀ p₁ k' →
      polynomial_index_bound_condition (combined_threshold_bound B T k₁ p₀ C₀ p₁ k')

def local_reconstruction_weight (g : ℕ) : ℕ := 2 ^ g + 2 * g

def polynomial_coefficient_condition_20 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : w_arith.scalar_extension_condition_1.EffectiveForm_1.PolynomialEliminationData ι) (g : ℕ), 𝒟.Sized_1 g →
    ∃ V : JacobianSystem ι, V.jacobian_level_condition (local_reconstruction_weight g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def polynomial_growth_condition_13 (extended_automorphy_subgroup : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), polynomial_system_size_condition ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : JacobianSystem ι, V.jacobian_level_condition (extended_automorphy_subgroup N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def local_reconstruction_polynomial_degree_bound (N : ℕ) : ℕ := N * N + 2 * N + 2

def combined_growth_bound_3 (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  local_reconstruction_weight (G₁ (local_reconstruction_polynomial_degree_bound N)) +
    G₂ ((T (local_reconstruction_weight (G₁ (local_reconstruction_polynomial_degree_bound N))) * (N + 1) + 1) *
        (local_reconstruction_weight (G₁ (local_reconstruction_polynomial_degree_bound N)) + 1) * (local_reconstruction_polynomial_degree_bound N + 1) + 2) ^ N *
      2 ^ local_reconstruction_weight (G₁ (local_reconstruction_polynomial_degree_bound N))

def polynomial_specialization_condition_86 : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), w_arith.scalar_extension_condition_1.EffectiveForm_1.weighted_valuation_extension_condition_1 G₁ → polynomial_coefficient_condition_20 →
    jacobian_power_ideal_membership_bound T C → w_arith.number_field_absolute_value_condition_33.polynomial_elimination_principle G₂ →
      polynomial_growth_condition_13 (combined_growth_bound_3 G₁ G₂ T)

def automorphy_index_bound (extended_automorphy_subgroup : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (extended_automorphy_subgroup N + N + 1) n + 8 * (extended_automorphy_subgroup N + 1) ^ 2

def multivariate_polynomial_condition_65 : Prop :=
  ∀ (extended_automorphy_subgroup : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), polynomial_growth_condition_13 extended_automorphy_subgroup → polynomial_index_bound_condition J₀ →
    uniform_polynomial_bound_condition_1 (automorphy_index_bound extended_automorphy_subgroup J₀)


def auxiliary_growth_index (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (OrthogonalParitySystem : ℕ → ℕ → ℕ → ℕ → ℕ) (AuxiliaryHypotheses : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := OrthogonalParitySystem N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + AuxiliaryHypotheses N' + 1)

def polynomial_family_condition_38 : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (OrthogonalParitySystem : ℕ → ℕ → ℕ → ℕ → ℕ) (AuxiliaryHypotheses : ℕ → ℕ),
    uniform_polynomial_bound_condition_1 J₀ → auxiliary_relation_vanishing_iff → theta_parameter_polynomial_bounds F → intermediate_field_condition_2 →
    skolem_prime_thresholds a' p₀ → skolem_sign_condition_3 → skolem_sequence_condition_1 →
    number_field_extension_condition_145 → auxiliary_relation_bound_condition a₁ OrthogonalParitySystem → arithmetic_error_of_dedekind_cone_bound →
    cone_log_height_growth AuxiliaryHypotheses → skolem_positivity_bound_2 (auxiliary_growth_index J₀ F a' p₀ a₁ OrthogonalParitySystem AuxiliaryHypotheses)

def polynomial_growth_bounds (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.LatticeThetaFunction g M ∧ 𝒞.jacobian_level_condition (G (g + M)) ∧
      𝒞.polynomial_degree_growth_condition g (g * matrix_size_bound_3 g - 2) b fun _ => G (g + M)

def generation_degree_bound (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def multivariate_polynomial_condition_47 : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), polynomial_growth_bounds G M₀ → skolem_positivity_bound_2 C →
    exists_extended_coordinates_with_divergence F → relative_height_eq_of_proportional_embeddings →
      uniform_matrix_estimate_on_multiples M₀ (generation_degree_bound G F C)

end w_arith.AbelianHeights_1
