import P.WittCoefficientSubmoduleMembership_M14404

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

def filtered_submodule_of_generators : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtered_submodule_condition 𝒪 𝓡 𝓕 len

def polynomial_evaluation_condition_32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι]
  (P : AnalyticCoordinateData K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ d * p ^ m) → P ∈ weight_filtration_1 p _ K 1 d

def normalized_index_sum : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (I : Mat_100 fun _ : ι => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 I = (∑ l, exists_ring_maps_with_nilpotent_images p I l : ℕ) / (p : ℝ) ^ m

def polynomial_exponent_bound_mono_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : AnalyticCoordinateData K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → polynomial_exponent_bound p m K Q D k e ε N →
    polynomial_exponent_bound p m K Q D k' e ε N

def is_polynomial_specialization_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (Q : AnalyticCoordinateData K (m + 1) ι) (I : Mat_100 fun _ : κ => m + 1), Q ∈ weight_filtration_1 p _ K 1 d → (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  (∀ l k, bounded_adjoin_representation p K (m + 1) w c (ν l k)) → (map_of_equiv_add_smul p m x ν Q).coeff I ∈ witt_evaluation_submodule p K (m + 1) w (c * d : ℕ)

def polynomial_degree_condition_115 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S] [Algebra K S]
  (n k k' : ℕ) (r : WittCoordinateLift p κ S) (e : κ' → κ), k ≤ k' → witt_coordinate_span_1 p K n k (r ∘ e) ≤ witt_coordinate_span_1 p K n k' r


structure SplitIndexSystem.WittPolynomialSystem {s r : ℕ} {φ : Type} (P : SplitIndexSystem s r φ) (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
    (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  deg_101 : P.RankLevelSizeBounds W T θ g
  degree_lt : D + 1 ≤ T
  eq_zero_of_grid_vanishing : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  g_lt_prime : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  witt_auxiliary_polynomial_of_char_p : witt_model_degree_condition p m K ρ D W θ Q
  vanishes_iff_valuation_lt_one : witt_polynomial_coordinate_condition_1 p m ρ θ g Q
  directional_derivative_eval : analytic_coordinate_bound p m B (T - 1) Q
  val_111 : P.AuxiliarySizeBounds z D W T e t
  units : P.ScaleSeparationBounds z (witt_expression_bound p m K w g)
  witt_jacobian_condition : witt_expression_bound p m K w g (witt_vector_mv_polynomial_eval p K z.x (complement_jacobian ρ))
  elements : P.absolute_value_predicate_condition z (bounded_adjoin_representation p K (m + 1) w g)

namespace SplitIndexSystem
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ R)
def indexed_block_matrix (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.valuation_comparison_of_linear_forms z j l k
def exists_chart_for_parameter_fiber (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse (z.u (P.shape f).real))
def indexed_coordinate_family_condition (p m T j : ℕ) (I : Mat_100 fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, exists_ring_maps_with_nilpotent_images p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * exists_ring_maps_with_nilpotent_images p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end SplitIndexSystem

def weighted_coordinate_set {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.indexed_coordinate_family_condition p m T j I ∧ (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I = c}

def witt_coordinate_span {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : WeightedLevelRepresentation s r φ (WittVector p S)) :
    Submodule K S :=
  witt_coordinate_span_1 p K (m + 1) k (witt_constraint_polynomials (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def polynomial_complexity_bound_6 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def generated_degree_bound (m D n : ℕ) : ℕ := polynomial_complexity_bound_6 m D n * ((n - 1) * (D + 1) + 1)


def polynomial_degree_condition_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (I : Mat_100 fun _ : Fin (s + r) => m + 1),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y s * p ^ m < r * T * p ^ m →
  (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z s) Q).coeff I ∈
    (𝔅 ⊔ witt_coordinate_span p m k ρ z) * witt_evaluation_submodule p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def polynomial_coefficient_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : Mat_100 fun _ : Fin (s + r) => m + 1),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m) * (map_of_equiv_add_smul p m z.x (P.exists_chart_for_parameter_fiber z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def polynomial_evaluation_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → (∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I ∈ 𝔅) →
  ∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.exists_chart_for_parameter_fiber z j f) Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def witt_evaluation_submodule_sup_bound_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : Mat_100 fun _ : Fin (s + r) => m + 1),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → (∀ I' : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, exists_ring_maps_with_nilpotent_images p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * exists_ring_maps_with_nilpotent_images p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_evaluation_submodule p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)


def bounded_inverse_indexed_block_matrix : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)), P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.indexed_block_matrix z j = 1 ∧ P.indexed_block_matrix z j * M = 1 ∧
    ∀ i l, bounded_adjoin_representation p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def polynomial_extension_condition_43 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ), P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  weighted_coordinate_set p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def polynomial_elimination_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  Γ = polynomial_complexity_bound_6 m D (s + r) → θ' ≤ generated_degree_bound m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  weighted_coordinate_set p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  wit_100 p m Γ (θ' + 1) z.x Q (𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def weighted_witt_coordinate_set_inclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1)) (f : φ), P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → wit_100 p m Γ θ' z.x Q (𝔄 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → weighted_coordinate_set p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  weighted_coordinate_set p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ witt_coordinate_span p m k ρ z) * witt_evaluation_submodule p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) : Submodule K S) : Set S)

def binary_nat_function_condition (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → wit_100 p m (polynomial_complexity_bound_6 m D (s + r)) (generated_degree_bound m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f) k ⊔ 𝔅 * witt_evaluation_submodule p K (m + 1) w k) ∧
    ∃ y ∈ witt_evaluation_submodule p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def polynomial_degree_of_elimination_conditions : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coeff_mem_submodule_product → is_polynomial_relation → polynomial_evaluation_condition_32 → polynomial_degree_condition_115 → polynomial_degree_condition_69
def parameter_fiber_polynomial_representation : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_homogeneity_condition → polynomial_exponent_bound_mono_1 → polynomial_evaluation_condition_32 → polynomial_coefficient_condition_4
def polynomial_parameter_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → witt_coefficient_submodule_membership → polynomial_evaluation_condition_4
def fixed_degree_polynomial_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_system_property → phase_action_polynomial_atlas_condition → polynomial_evaluation_condition_32 →
  polynomial_coefficient_condition_4 → polynomial_evaluation_condition_4 → witt_evaluation_submodule_sup_bound_1
def polynomial_degree_condition_48 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → bounded_inverse_indexed_block_matrix
def auxiliary_polynomial_reduction : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → witt_coefficient_submodule_membership → bounded_inverse_indexed_block_matrix → polynomial_extension_condition_43
def mv_polynomial_identity : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → map_of_equiv_add_smul_one_eq_shift → polynomial_evaluation_condition_32 → bounded_inverse_indexed_block_matrix → polynomial_elimination_condition
def auxiliary_estimate_of_growth : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_system_property → polynomial_evaluation_condition_32 → polynomial_degree_condition_69 → witt_evaluation_submodule_sup_bound_1 → polynomial_extension_condition_43 →
  weighted_witt_coordinate_set_inclusion
def parameter_fiber_polynomial_interpolation : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → normalized_index_sum → ∀ G, is_polynomial_degree_bound G → binary_nat_function_condition G
def absolute_growth_of_uniform_polynomial_bound : Prop := filtered_submodule_of_generators → SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_evaluation_condition_32 → is_polynomial_specialization_1 → polynomial_degree_condition_115 →
  normalized_index_sum → weighted_witt_coordinate_set_inclusion → polynomial_elimination_condition → ∀ G, binary_nat_function_condition G → absolute_value_growth_bound_1 G

end w_arith.FixedDegree_1
