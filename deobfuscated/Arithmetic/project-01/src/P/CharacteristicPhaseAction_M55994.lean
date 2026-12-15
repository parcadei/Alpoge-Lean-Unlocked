import P.PolynomialSizeBounds_M30886

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : Mat_100 fun _ : κ => m + 1) : ℕ := Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def map_of_equiv_add_smul [Fintype κ] (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) ι) : Pol_101 S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S k) Q
def wit_100 (Γ θ : ℕ) (x : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def witt_expression_bound (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ) (a : WittVector p S) : Prop :=
  bounded_adjoin_representation p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ bounded_adjoin_representation p K (m + 1) w c a'
def analytic_coordinate_bound (B T : ℕ) (Q : AnalyticCoordinateData K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (map_of_equiv_add_smul p m (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    exists_ring_maps_with_nilpotent_images p I () ≤ T * p ^ m
def witt_polynomial_coordinate_condition_1 {σ ν : Type} [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (complement_jacobian ρ)).coeff 0 ^ (E * p ^ m) * Q ∈
    wronskian_bounds_of_group_data p K (m + 1) θ k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weight_filtration_1 p _ K 1 k
end Defs

def witt_lift_polynomial_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, witt_model_degree_condition p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q ∧
      witt_polynomial_coordinate_condition_1 p (2 ^ l) ρ (card ν * (l - y - 4)) (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      analytic_coordinate_bound p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def witt_coordinate_polynomial_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (Mat_100 fun _ : κ => m + 1) → (Mat_100 fun _ : μ => m + 1) → AnalyticCoordinateData K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I' i) ∧ (∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S)) (I : Mat_100 fun _ : μ => m + 1),
      (∀ (ι : Type) (x : WittCoordinateLift p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : AnalyticCoordinateData K (m + 1) ι),
        (map_of_equiv_add_smul p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (map_of_equiv_add_smul p m x ν Q).support, (map_of_equiv_add_smul p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : WittCoordinateLift p κ S) (Q : AnalyticCoordinateData K (m + 1) κ), (map_of_equiv_add_smul p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)

def CharacteristicPhaseAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (RelationTerm fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (Pol_101 S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧ (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : Mat_100 fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def polynomial_inverse_mod_high_degree : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) → (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧ (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support, t < a.degree

def polynomial_vanishing_hypothesis : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ) (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f : MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def polynomial_system_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : Mat_100 fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → B < p →
  2 * card ι * d < B → Q ∈ weight_filtration_1 p _ K 1 d → analytic_coordinate_bound p m B T Q → (∀ l a, bounded_adjoin_representation p K (m + 1) w c (ν l a)) →
  wit_100 p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k →
    (map_of_equiv_add_smul p m x ν Q).coeff I ∈ 𝔅 * witt_evaluation_submodule p K (m + 1) w (c * d : ℕ)

def witt_coeff_mem_submodule_product : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ ν)) (x : WittCoordinateLift p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_filtration_1 p _ K 1 k → witt_polynomial_coordinate_condition_1 p m ρ t k Q → (∀ l, bounded_adjoin_representation p K (m + 1) w c (x l) ∧ ∀ a, bounded_adjoin_representation p K (m + 1) w c (v l a)) →
  witt_expression_bound p m K w c (witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)) → wit_100 p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, exists_ring_maps_with_nilpotent_images p I a + 3 * p ^ m ≤ t * p ^ m → (map_of_equiv_add_smul p m x v Q).coeff I ∈
    (𝔅 ⊔ witt_coordinate_span_1 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_vector_mv_polynomial_eval p K x (ρ i.1)) fun a => ∑ l, witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i.1)) * v l a) *
      witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def polynomial_homogeneity_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AnalyticCoordinateData K (m + 1) ι) (e : ι → ℤ) (x u' t : WittCoordinateLift p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : Mat_100 fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k → Q ∈ weight_filtration_1 p _ K 1 k →
  polynomial_exponent_bound p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) → (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → witt_expression_bound p m K w c u →
  (∀ l, witt_expression_bound p m K w c (x l)) → (∀ i, bounded_adjoin_representation p K (m + 1) w c (y i)) → wit_100 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (map_of_equiv_add_smul p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      witt_evaluation_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * witt_evaluation_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def phase_action_polynomial_atlas_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : Mat_100 fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) → (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m → (∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, exists_ring_maps_with_nilpotent_images p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, exists_ring_maps_with_nilpotent_images p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, exists_ring_maps_with_nilpotent_images p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        witt_evaluation_submodule p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def is_polynomial_degree_bound (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι] [DecidableEq ι]
    (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 → (∀ a ∈ Q.support, ∀ i, exists_ring_maps_with_nilpotent_images p a i ≤ d * p ^ m) →
    (∀ I, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      witt_evaluation_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0)) (G m d * (t + 1) : ℕ) ⊔
      𝔅 * witt_evaluation_submodule p K (m + 1) x (G m d * (t + 1) : ℕ)

def multivariate_polynomial_of_frame_conditions : Prop := number_field_differential_condition_4 → period_index_condition → witt_lift_polynomial_condition
def exists_auxiliary_matrix : Prop := CharacteristicPhaseAction → witt_coordinate_polynomial_condition
def phase_action_mv_polynomial_hypothesis : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → witt_coordinate_polynomial_condition → polynomial_vanishing_hypothesis → polynomial_system_property
def polynomial_weight_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → polynomial_inverse_mod_high_degree → witt_coeff_mem_submodule_product
def polynomial_homogeneity_of_phase_action : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → CharacteristicPhaseAction → witt_coordinate_polynomial_condition → polynomial_homogeneity_condition
def shifted_hom_congruence_condition : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → siegel_generator_iteration_bounds → (∀ a, number_field_relation_condition_2 a (hom_congruence_of_trace_nondegenerate a 1)) →
  is_polynomial_degree_bound fun m d => hom_congruence_of_trace_nondegenerate (m + 2) 2 d

end w_arith.FixedDegree_1
