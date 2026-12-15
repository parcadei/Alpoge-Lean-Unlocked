import P.SmoothDiscriminantChart_M72512
import P.ValuativeRankOneBounds_M81933

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def lift_witt_polynomial_coordinates {S σ ν : Type} [CommRing S] (x : WittCoordinateLift p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    WittCoordinateLift p (σ ⊕ ν) (Pol_101 S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def truncation_ideal (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (Pol_101 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def witt_evaluation_mem_truncation_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : AnalyticCoordinateData K (m + 1) ν), 2 * m + 2 ≤ Γ →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
    ev K _ (fun i => witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (witt_vector_mv_polynomial_eval p K x (ρ i)) +
          exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ truncation_ideal p m Γ T (σ ⊕ ν) S

def witt_eval_coeff_mem_coordinate_span : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : AnalyticCoordinateData K (m + 1) ν) (I : Mat_100 fun _ : σ ⊕ ν => m + 1),
  M ∈ weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 t ⊓ weight_filtration_1 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, exists_ring_maps_with_nilpotent_images p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ witt_coordinate_span_1 p K (m + 1) k r

def witt_coeff_mem_evaluation_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (I : Mat_100 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g → B ∈ weight_filtration_1 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (lift_witt_polynomial_coordinates p m x g) B).coeff I ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def polynomial_solution_criterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) → witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) →
  SmoothDiscriminantChart p m K w ((c + k + 2) ^ 4) T (witt_substitution_family p ρ x) g →
    ∃ V : Pol_101 S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ witt_evaluation_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (witt_vector_mv_polynomial_eval p K (lift_witt_polynomial_coordinates p m x g) (complement_jacobian ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        truncation_ideal p m Γ T (σ ⊕ ν) S

def polynomial_system_of_characteristic_phase : Prop := CharacteristicPhaseAction → witt_evaluation_mem_truncation_ideal
def positive_char_specialization : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coeff_mem_evaluation_submodule
def polynomial_change_of_variables : Prop :=
  SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → polynomial_solution_criterion

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V
open Fintype (card)

def diagonal_index_lower_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : Mat_100 fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def scaled_witt_coeff_mem_evaluation_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      SeparatingFormFamily.witt_evaluation_submodule p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def homogeneous_polynomial_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S)
      (σ : Fin N → ℕ)
  (J : Mat_100 fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ SeparatingFormFamily.witt_evaluation_submodule p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def polynomial_embedding_condition : Prop := scaled_witt_coeff_mem_evaluation_submodule → homogeneous_polynomial_condition_3
def polynomial_height_condition_5 : Prop := diagonal_index_lower_bound → homogeneous_polynomial_condition_3 → phase_action_polynomial_atlas_condition

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

def multivariate_polynomial_hypothesis_9 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtered_submodule_condition 𝒪 𝓡 𝓕 len

def is_polynomial_relation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p]
    [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ)
      (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → witt_polynomial_coordinate_condition_1 p m ρ θ k Q → witt_polynomial_coordinate_condition_1 p m ρ θ' k' Q

def map_of_equiv_add_smul_one_eq_shift : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι), map_of_equiv_add_smul p m x 1 Q = shift p m x Q

def witt_coefficient_submodule_membership : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition →
    ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, bounded_adjoin_representation p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : Mat_100 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I i < d →
    (map_of_equiv_add_smul p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : Mat_100 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I i < d →
    (map_of_equiv_add_smul p m x (ν * a) Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (c * θ : ℕ)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

def filtered_submodule_of_generators : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtered_submodule_condition 𝒪 𝓡 𝓕 len

def polynomial_evaluation_condition_32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
    [DecidableEq ι]
  (P : AnalyticCoordinateData K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ d * p ^ m) → P ∈ weight_filtration_1 p _ K 1 d

def normalized_index_sum : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι]
  (I : Mat_100 fun _ : ι => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 I = (∑ l, exists_ring_maps_with_nilpotent_images p I l : ℕ) / (p : ℝ) ^ m

def polynomial_exponent_bound_mono_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : AnalyticCoordinateData K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → polynomial_exponent_bound p m K Q D k e ε N →
    polynomial_exponent_bound p m K Q D k' e ε N

def is_polynomial_specialization_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S))
      (w : η → WittVector p S)
  (Q : AnalyticCoordinateData K (m + 1) ι) (I : Mat_100 fun _ : κ => m + 1), Q ∈ weight_filtration_1 p _ K 1 d →
      (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l)) →
  (∀ l k, bounded_adjoin_representation p K (m + 1) w c (ν l k)) →
      (map_of_equiv_add_smul p m x ν Q).coeff I ∈ witt_evaluation_submodule p K (m + 1) w (c * d : ℕ)

def polynomial_degree_condition_115 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S]
    [Algebra K S]
  (n k k' : ℕ) (r : WittCoordinateLift p κ S) (e : κ' → κ), k ≤ k' → witt_coordinate_span_1 p K n k (r ∘ e) ≤ witt_coordinate_span_1 p K n k' r

structure SplitIndexSystem.WittPolynomialSystem {s r : ℕ} {φ : Type} (P : SplitIndexSystem s r φ) (p : ℕ) [Fact p.Prime]
    (m D W T θ B e t g : ℕ)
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
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse
      (z.u (P.shape f).real))
def indexed_coordinate_family_condition (p m T j : ℕ) (I : Mat_100 fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, exists_ring_maps_with_nilpotent_images p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * exists_ring_maps_with_nilpotent_images p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end SplitIndexSystem

def weighted_coordinate_set {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ (WittVector p S))
        (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.indexed_coordinate_family_condition p m T j I ∧
      (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I = c}

def witt_coordinate_span {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
        (z : WeightedLevelRepresentation s r φ (WittVector p S)) :
    Submodule K S :=
  witt_coordinate_span_1 p K (m + 1) k (witt_constraint_polynomials (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def polynomial_complexity_bound_6 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def generated_degree_bound (m D n : ℕ) : ℕ := polynomial_complexity_bound_6 m D n * ((n - 1) * (D + 1) + 1)

def polynomial_degree_condition_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : Fin (s + r) => m + 1),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y s * p ^ m < r * T * p ^ m →
  (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z s) Q).coeff I ∈
    (𝔅 ⊔ witt_coordinate_span p m k ρ z) * witt_evaluation_submodule p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def polynomial_coefficient_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : Mat_100 fun _ : Fin (s + r) => m + 1),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W * p ^ m) *
      (map_of_equiv_add_smul p m z.x (P.exists_chart_for_parameter_fiber z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def polynomial_evaluation_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → (∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I ∈ 𝔅) →
  ∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.exists_chart_for_parameter_fiber z j f) Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def witt_evaluation_submodule_sup_bound_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : Mat_100 fun _ : Fin (s + r) => m + 1),
  P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  wit_100 p m Γ θ' z.x Q 𝔅 → (∀ I' : Mat_100 fun _ : Fin (s + r) => m + 1,
          index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, exists_ring_maps_with_nilpotent_images p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, exists_ring_maps_with_nilpotent_images p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * exists_ring_maps_with_nilpotent_images p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_evaluation_submodule p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)

def bounded_inverse_indexed_block_matrix : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)),
      P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.indexed_block_matrix z j = 1 ∧
      P.indexed_block_matrix z j * M = 1 ∧
    ∀ i l, bounded_adjoin_representation p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def polynomial_extension_condition_43 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ),
      P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  weighted_coordinate_set p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : Mat_100 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, exists_ring_maps_with_nilpotent_images p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z j) Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def polynomial_elimination_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  Γ = polynomial_complexity_bound_6 m D (s + r) → θ' ≤ generated_degree_bound m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  weighted_coordinate_set p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  wit_100 p m Γ (θ' + 1) z.x Q (𝔅 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def weighted_witt_coordinate_set_inclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1))
  (f : φ), P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
      wit_100 p m Γ θ' z.x Q (𝔄 * witt_evaluation_submodule p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → weighted_coordinate_set p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  weighted_coordinate_set p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ witt_coordinate_span p m k ρ z) * witt_evaluation_submodule p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) :
        Submodule K S) : Set S)

def binary_nat_function_condition (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type)
  (P : SplitIndexSystem s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
  (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → wit_100 p m (polynomial_complexity_bound_6 m D (s + r))
      (generated_degree_bound m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f) k ⊔ 𝔅 * witt_evaluation_submodule p K (m + 1) w k) ∧
    ∃ y ∈ witt_evaluation_submodule p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def polynomial_degree_of_elimination_conditions : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coeff_mem_submodule_product → is_polynomial_relation → polynomial_evaluation_condition_32 →
    polynomial_degree_condition_115 → polynomial_degree_condition_69
def parameter_fiber_polynomial_representation : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_homogeneity_condition → polynomial_exponent_bound_mono_1 → polynomial_evaluation_condition_32 →
    polynomial_coefficient_condition_4
def polynomial_parameter_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → witt_coefficient_submodule_membership → polynomial_evaluation_condition_4
def fixed_degree_polynomial_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_system_property → phase_action_polynomial_atlas_condition →
    polynomial_evaluation_condition_32 →
  polynomial_coefficient_condition_4 → polynomial_evaluation_condition_4 → witt_evaluation_submodule_sup_bound_1
def polynomial_degree_condition_48 : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → bounded_inverse_indexed_block_matrix
def auxiliary_polynomial_reduction : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → witt_coefficient_submodule_membership → bounded_inverse_indexed_block_matrix →
    polynomial_extension_condition_43
def mv_polynomial_identity : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → map_of_equiv_add_smul_one_eq_shift → polynomial_evaluation_condition_32 → bounded_inverse_indexed_block_matrix →
    polynomial_elimination_condition
def auxiliary_estimate_of_growth : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_system_property → polynomial_evaluation_condition_32 → polynomial_degree_condition_69 → witt_evaluation_submodule_sup_bound_1 →
    polynomial_extension_condition_43 →
  weighted_witt_coordinate_set_inclusion
def parameter_fiber_polynomial_interpolation : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → normalized_index_sum → ∀ G, is_polynomial_degree_bound G → binary_nat_function_condition G
def absolute_growth_of_uniform_polynomial_bound : Prop := filtered_submodule_of_generators → SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_evaluation_condition_32 → is_polynomial_specialization_1 →
    polynomial_degree_condition_115 →
  normalized_index_sum → weighted_witt_coordinate_set_inclusion → polynomial_elimination_condition → ∀ G, binary_nat_function_condition G → absolute_value_growth_bound_1 G

end w_arith.FixedDegree_1

end
