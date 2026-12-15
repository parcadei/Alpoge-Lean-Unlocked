import P.PolynomialSizeBounds_M30886
import P.SharpInequalityOfRelativeAbc_M01979

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : Mat_100 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def map_of_equiv_add_smul [Fintype κ] (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) ι) :
    Pol_101 S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k,
      WittVector.map C (ν l k) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S k) Q
def wit_100 (Γ θ : ℕ) (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def witt_expression_bound (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ)
    (a : WittVector p S) : Prop :=
  bounded_adjoin_representation p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ bounded_adjoin_representation p K (m + 1) w c a'
def analytic_coordinate_bound (B T : ℕ) (Q : AnalyticCoordinateData K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (map_of_equiv_add_smul p m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    exists_ring_maps_with_nilpotent_images p I () ≤ T * p ^ m
def witt_polynomial_coordinate_condition_1 {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (complement_jacobian ρ)).coeff
      0 ^ (E * p ^ m) * Q ∈
    wronskian_bounds_of_group_data p K (m + 1) θ k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_filtration_1
        p _ K 1 k
end Defs

def witt_lift_polynomial_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
    [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, witt_model_degree_condition p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q ∧
      witt_polynomial_coordinate_condition_1 p (2 ^ l) ρ (card ν * (l - y - 4))
          (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      analytic_coordinate_bound p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def witt_coordinate_polynomial_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p]
    [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (Mat_100 fun _ : κ => m + 1) →
      (Mat_100 fun _ : μ => m + 1) → AnalyticCoordinateData K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I' i) ∧
        (∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S))
        (I : Mat_100 fun _ : μ => m + 1),
      (∀ (ι : Type) (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) ι),
        (map_of_equiv_add_smul p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (map_of_equiv_add_smul p m x ν Q).support,
              (map_of_equiv_add_smul p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : WittCoordinateLift p κ S) (Q : AnalyticCoordinateData K (m + 1) κ), (map_of_equiv_add_smul p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2)
            (M I' I)

def CharacteristicPhaseAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (RelationTerm fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (Pol_101 S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧
      (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : Mat_100 fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight
            (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def polynomial_inverse_mod_high_degree : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι]
    (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) →
      (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧
        (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support,
          t < a.degree

def polynomial_vanishing_hypothesis : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ)
    (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f :
      MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def polynomial_system_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : Mat_100 fun _ : κ => m + 1) (k : κ), 2 * m ≤
      Γ → B < p →
  2 * card ι * d < B → Q ∈ weight_filtration_1 p _ K 1 d → analytic_coordinate_bound p m B T Q →
      (∀ l a, bounded_adjoin_representation p K (m + 1) w c (ν l a)) →
  wit_100 p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k →
    (map_of_equiv_add_smul p m x ν Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (c * d : ℕ)

def witt_coeff_mem_submodule_product : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_filtration_1 p _ K 1 k → witt_polynomial_coordinate_condition_1 p m ρ t k Q →
      (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a)) →
  witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) → wit_100 p m Γ θ x Q 𝔅 →
      index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a + 3 * p ^ m ≤ t * p ^ m → (map_of_equiv_add_smul p m x v Q).coeff I ∈
    (𝔅 ⊔ witt_coordinate_span_1 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_vector_mv_polynomial_eval p K x (ρ i.1)) fun a => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l a) *
      witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def polynomial_homogeneity_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ)
      (x u' t : WittCoordinateLift p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k →
      Q ∈ weight_filtration_1 p _ K 1 k →
  polynomial_exponent_bound p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) →
      (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → witt_expression_bound p m K w c u →
  (∀ l, witt_expression_bound p m K w c (x l)) → (∀ i, bounded_adjoin_representation p K (m + 1) w c (y i)) → wit_100 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (map_of_equiv_add_smul p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      witt_evaluation_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def phase_action_polynomial_atlas_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : Mat_100 fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
      (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
      (∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, exists_ring_maps_with_nilpotent_images p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val,
          (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        witt_evaluation_submodule p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def is_polynomial_degree_bound (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι]
      [DecidableEq ι]
    (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 →
        (∀ a ∈ Q.support, ∀ i, exists_ring_maps_with_nilpotent_images p a i ≤ d * p ^ m) →
    (∀ I, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      witt_evaluation_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0))
          (G m d * (t + 1) : ℕ) ⊔
      𝔅 * witt_evaluation_submodule p K (m + 1) x (G m d * (t + 1) : ℕ)

def multivariate_polynomial_of_frame_conditions : Prop := number_field_differential_condition_4 → period_index_condition → witt_lift_polynomial_condition
def exists_auxiliary_matrix : Prop := CharacteristicPhaseAction → witt_coordinate_polynomial_condition
def phase_action_mv_polynomial_hypothesis : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_vanishing_hypothesis → polynomial_system_property
def polynomial_weight_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → polynomial_inverse_mod_high_degree →
    witt_coeff_mem_submodule_product
def polynomial_homogeneity_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → polynomial_homogeneity_condition
def shifted_hom_congruence_condition : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → siegel_generator_iteration_bounds → (∀ a, number_field_relation_condition_2 a (hom_congruence_of_trace_nondegenerate a 1)) →
  is_polynomial_degree_bound fun m d => hom_congruence_of_trace_nondegenerate (m + 2) 2 d

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open w_arith.One (lead local_section_absolute_value_condition absolute_value_condition_11 degree_cutoff)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Fintype (card)

structure ValuativeRankOneBounds (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def ValuativeRankOneBounds.valuation_weight_bound {ι : Type} (κ : ValuativeRankOneBounds ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure SplitIndexSystem (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → ValuativeRankOneBounds (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure WeightedLevelRepresentation (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev PolynomialVariable (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option
    (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace SplitIndexSystem
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ R)
def valuation_comparison_of_linear_forms (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def eval2_pderiv_sum_smul_map (j : Option (Fin (s + 1))) (f : φ) : PolynomialVariable s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def AuxiliarySizeBounds (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f,
    let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.coordinate_pow_mem_of_homogeneous_system D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
          z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def ScaleSeparationBounds (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j :
    Fin (s + 1),
  q ((P.valuation_comparison_of_linear_forms z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def absolute_value_predicate_condition (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧
    (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.eval2_pderiv_sum_smul_map z j f i)
def RankLevelSizeBounds (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧
    (∀ f, (P.shape f).valuation_weight_bound W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i,
      P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end SplitIndexSystem

def witt_constraint_polynomials {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R)
    (z : WeightedLevelRepresentation s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def absolute_value_growth_bound_1 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : SplitIndexSystem s r φ),
  P.RankLevelSizeBounds W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B →
      m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ pro_100 : ℕ → Option (Fin (s + 1)),
    (∀ a j, pro_100 a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
      (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r))
      (z : WeightedLevelRepresentation s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      witt_model_degree_condition p m K ρ D W θ Q → witt_polynomial_coordinate_condition_1 p m ρ θ g Q → analytic_coordinate_bound p m B (T - 1) Q →
          P.AuxiliarySizeBounds z D W T e t →
      P.ScaleSeparationBounds z (witt_expression_bound p m K w g) → witt_expression_bound p m K w g (witt_vector_mv_polynomial_eval p K z.x (complement_jacobian ρ)) →
      P.absolute_value_predicate_condition z (bounded_adjoin_representation p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, filtered_submodule_condition (witt_evaluation_submodule p K (m + 1) w k)
        (witt_coordinate_span_1 p K (m + 1) k (witt_constraint_polynomials (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (pro_100 a) f).coeff 0 ^ p ^ m} * witt_evaluation_submodule p K (m + 1)
            (P.eval2_pderiv_sum_smul_map z (pro_100 a) f) k) len

def split_index_coordinate_realization : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : SplitIndexSystem s r φ)
    (𝓛 : PointedFieldExtension (Fin s) r),
  P.RankLevelSizeBounds W T θ g → 𝓛.Pol_100 g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : Int_103 𝓛.γ ι (PolynomialVariable s r) φ (Option (Fin (s + 1)))
      (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.Pol_100 ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), eval_nested_mv_polynomial c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a =
          E * eval_nested_mv_polynomial c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : WeightedLevelRepresentation s r φ R, P.AuxiliarySizeBounds z D W T e t ∧ P.ScaleSeparationBounds z q' ∧
          q' (eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i))) ∧
        P.absolute_value_predicate_condition z q ∧ (∀ j f, z.β j f = E * eval_nested_mv_polynomial c x (𝒜.β j f) ∧ ∀ i, P.eval2_pderiv_sum_smul_map z j f i =
            E * eval_nested_mv_polynomial c x (𝒜.z j f i)) ∧
        ∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = eval_nested_mv_polynomial c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F) (q : F → Prop), P.AuxiliarySizeBounds z D W T e t →
        P.ScaleSeparationBounds z (· ≠ 0) →
      eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 → P.absolute_value_predicate_condition z q → ∃ x : ι → F,
          (∀ l, q (x l)) ∧
        eval_nested_mv_polynomial c x 𝒜.D ≠ 0 ∧ (∀ j f, eval_nested_mv_polynomial c x (𝒜.β j f) / eval_nested_mv_polynomial c x 𝒜.D = z.β j f ∧
          ∀ i, eval_nested_mv_polynomial c x (𝒜.z j f i) / eval_nested_mv_polynomial c x 𝒜.D = P.eval2_pderiv_sum_smul_map z j f i) ∧
        ∀ i, eval_nested_mv_polynomial c x (𝒜.ρ i) = witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i

def place_sum_log_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι]
    (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) →
      (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * logarithmic_field_height F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (infinite_place_bounds_1 : InfinitePlace F → ValuativeRankOneBounds ι)
      (κ₁ : FinitePlace F → ValuativeRankOneBounds ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (infinite_place_bounds_1 w).valuation_weight_bound W ∧ (infinite_place_bounds_1 w).real = true ∧ (infinite_place_bounds_1 w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(infinite_place_bounds_1 w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_bounds_1 w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).valuation_weight_bound W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (infinite_place_bounds_1 w).coordinate_pow_mem_of_homogeneous_system D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).coordinate_pow_mem_of_homogeneous_system D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F *
          (10 * (K + 1) ^ 2 * J)

def partial_sum_le_place_and_height_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ)
    (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F,
        w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * logarithmic_field_height F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
        (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F,
          w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * logarithmic_field_height F)

def absolute_value_comparison_1 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L)
    (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, Quo_100 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.row_100 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤
          c * w (lead M τ j)

def exists_nonzero_vec_mul_place_bounds {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F)
    (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, finite_place_vector_condition w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def place_growth_condition (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
    (K k s r D W T θ y g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W →
      (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T →
      W ≤ g → 𝓛.Pol_100 g →
  EtaleSolution 𝓛 c x V A → G g * (height_1 c + logarithmic_field_height F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      ¬ exists_nonzero_vec_mul_place_bounds x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : SplitIndexSystem s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
      P.RankLevelSizeBounds W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : WeightedLevelRepresentation s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧
        P.AuxiliarySizeBounds z D W T e (G g) ∧
      P.ScaleSeparationBounds z (· ≠ 0) ∧ P.absolute_value_predicate_condition z (ht · ≤ G g * J) ∧
          (∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.eval2_pderiv_sum_smul_map z j (a w) i) ≤ 1) ∧
          (∀ j (w : FinitePlace F) i, w (P.eval2_pderiv_sum_smul_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤
          place_selection_height (z.β j) a b

def hei_104 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def rank_one_number_field_absolute_value_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ)
    (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K →
      𝓛.Pol_100 (2 ^ 2 ^ L) → EtaleSolution 𝓛 c x V A →
  (2 ^ 2 ^ hei_104 K k L s : ℕ) * (height_1 c + number_field_bound (2 ^ hei_104 K k L s) F) ≤ J → ∑ l,
      ht (x l) ≤ K * J →
  exists_nonzero_vec_mul_place_bounds x V (J / k)

def number_field_absolute_value_bound_2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Pol_100 (2 ^ 2 ^ L) →
  coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  let M := hei_104 (degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (height_1 c + number_field_bound (2 ^ M) k) ≤ ht x₀ →
      bounded_field_coordinates g (g * height_1 c) (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e)

def absolute_value_growth_of_degree_bound : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_system_property → witt_coeff_mem_submodule_product → polynomial_homogeneity_condition →
    phase_action_polynomial_atlas_condition →
  ∀ G, is_polynomial_degree_bound G → absolute_value_growth_bound_1 G
def absolute_value_condition_of_height_conjecture : Prop := bombieri_lang_height_conjecture_1 → split_index_coordinate_realization
def rank_one_absolute_value_product_condition : Prop := placewise_absolute_value_bound → intermediate_field_bound_8 → place_sum_log_bound
def uniform_absolute_value_bound_3 : Prop := logarithmic_height_finite_place_condition → partial_sum_le_place_and_height_bound
def fixed_degree_place_criterion : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → logarithmic_height_finite_place_condition → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) →
    local_section_absolute_value_condition → place_sum_log_bound →
  partial_sum_le_place_and_height_bound → absolute_value_comparison_1 → place_growth_condition (hom_congruence_of_trace_nondegenerate 0 2)
def absolute_value_condition_of_polynomial_bounds : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → SeparatingFormFamily.polynomial_elimination_condition_70 → witt_lift_polynomial_condition →
    (absolute_value_growth_bound_1 fun m d => hom_congruence_of_trace_nondegenerate (m + 2) 2 d) →
  split_index_coordinate_realization → place_growth_condition (hom_congruence_of_trace_nondegenerate 0 2) → (not_forall_place_selection_height_ge fun y => (y + 2) ^ 10 ^ 20) → rank_one_number_field_absolute_value_condition
def relative_abc_fixed_degree_reduction : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → uniform_polynomial_condition →
    (∀ d, field_bound_condition d (hom_congruence_of_trace_nondegenerate d 3)) → bounded_polynomial_coordinates_and_derivatives →
  generator_and_evaluation_height_bounds → bounded_directional_polynomial_tests → rank_one_number_field_absolute_value_condition → number_field_absolute_value_bound_2
def number_field_height_bound_condition : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → effective_faltings_coset_bound_candidate → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3)) →
    generator_and_evaluation_height_bounds →
  number_field_absolute_value_bound_2 → AbcRelativeFixedDegree_1

end w_arith.FixedDegree_1

end
