import P.PolynomialExpressionBoundMapOfMonomial_M25788

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open Fintype (card)

def coordinate_relation_term_3 {ι : Type} (m : ℕ) (i : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def coordinate_relation_term_1 {ι : Type} (m : ℕ) (v : ι × Fin m) : RelationTerm fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def reindex_integral_polynomial_model (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) : AnalyticCoordinateData K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => coordinate_relation_term_3 m (e.symm i)) (q.coeff b) *
    (∏ i, X (coordinate_relation_term_3 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b)) *
    ∏ v ∈ b.support, X (coordinate_relation_term_1 m (e.symm v.1, v.2)) ^ b v

def bounded_monomial_subspace (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def reindex_witt_polynomial {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def witt_system_polynomial {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def weighted_coordinate_substitution (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) :
    GradedVanishingFiltration (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (siegel_family_bound p) b)) * ∏ v ∈ b.support, η v ^ b v

def witt_polynomial_condition : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def multivariate_polynomial_condition_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), prime_characteristic_field_condition p K → number_field_differential_condition_4 →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    GradedVanishingFiltration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, weighted_polynomial_relation_1 (siegel_family_bound p) (siegel_family_bound p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * siegel_family_bound p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ bounded_monomial_subspace p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    weighted_polynomial_relation_1 (siegel_family_bound p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, weighted_polynomial_relation_1 (block_coordinate_index p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (graded_coordinate_endomorphism p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (block_coordinate_index p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (weighted_coordinate_substitution p K D (W * p ^ m) (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) η
          q).coeff b = 0

def polynomial_specialization_condition_82 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ bounded_monomial_subspace p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ D * p ^ m) →
    ∀ a ∈ (reindex_integral_polynomial_model p K e m D q).support, ∀ l, exists_ring_maps_with_nilpotent_images p a l ≤ (D + 1) * p ^ m

def polynomial_coefficient_condition_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ D * p ^ m) → q ≠ 0 → reindex_integral_polynomial_model p K e m D q ≠ 0

def polynomial_specialization_criterion_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      GradedVanishingFiltration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : WittCoordinateLift p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det).coeff
        0 ^ (2 * siegel_family_bound p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_vector_mv_polynomial_eval p K x (reindex_witt_polynomial e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : GradedVanishingFiltration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ D * p ^ (2 ^ l)) → weighted_polynomial_relation_1 (siegel_family_bound p) w q →
  (∀ b, (∃ i, Finsupp.weight (block_coordinate_index p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (weighted_coordinate_substitution p K D w (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) η q).coeff b = 0) →
  mem_witt_ideal_saturation p (2 ^ l) K ρ (card ν * (l - y - 4)) (reindex_integral_polynomial_model p K e (2 ^ l) D q)

def polynomial_degree_condition_122 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  matrix_action_condition_1 p K ∧ polynomial_order_transfer p K ∧ scalar_extension_condition_2 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : GradedVanishingFiltration (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ bounded_monomial_subspace p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ D * p ^ m) → weighted_polynomial_relation_1 (siegel_family_bound p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, weighted_polynomial_relation_1 (block_coordinate_index p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (graded_coordinate_endomorphism p _ m e' i₀ q)) →
  ∀ e' ε N, exponent_vector_bound p D W e' ε N →
    polynomial_exponent_bound p m K (reindex_integral_polynomial_model p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def multivariate_degree_hypothesis : Prop := multivariate_polynomial_condition_28 → polynomial_specialization_condition_82 → polynomial_coefficient_condition_35 →
  polynomial_specialization_criterion_3 → polynomial_degree_condition_122 → polynomial_evaluation_condition_39

end w_arith.V.CoprimeSumHypotheses

end

end

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def theta_function_transform (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : AnalyticCoordinateData K (m + 1) ι :=
  (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def eval_relation_term (x : WittCoordinateLift p ι Ω) (v : RelationTerm fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def witt_coordinate_eval_2 (T : Finset ι) (x : WittCoordinateLift p ι Ω) :
    AnalyticCoordinateData K (m + 1) ι →ₐ[K] MvPolynomial (RelationTerm fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (eval_relation_term (m := m) x v) else X v
end Defs

def polynomial_system_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittCoordinateLift p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (theta_function_transform (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def exists_multiplier_mem_span_of_witt_eval : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : WittCoordinateLift p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (AnalyticCoordinateData K (m + 1) ι)) (f : AnalyticCoordinateData K (m + 1) ι) (s : MvPolynomial (RelationTerm fun _ : ι => m + 1) Ω),
    eval (eval_relation_term x) s ≠ 0 →
    s * witt_coordinate_eval_2 T x f ∈ Ideal.span (witt_coordinate_eval_2 T x '' G) →
    ∃ s' : AnalyticCoordinateData K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def multivariate_condition_of_system_and_relation : Prop := polynomial_system_condition_3 → exists_multiplier_mem_span_of_witt_eval → substitution_condition_of_polynomial_frame

end w_arith.V.CoprimeSumHypotheses

end

end
