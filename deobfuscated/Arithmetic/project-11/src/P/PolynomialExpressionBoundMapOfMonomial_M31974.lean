import P.Bounded_M51105
import P.WeightedIntegralsEqDiagonal_M96987
import P.TorusApproximationOfLinearMaps_M47533
import P.PairedGeneratorFrames_M93603

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.EffectiveForm_1
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def relation_term_weight_2 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def UniformSectionFrameBounds {ι S : Type} [CommRing S] (w : ℕ) (P : Pol_101 S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) a

def weighted_sum_on_count_fibre {ι S : Type} [CommRing S] (w : ℕ) (P : Pol_101 S fun _ : ι => m + 1) : Pol_101 S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => relation_term_weight_2 p m v.1.2) w P

def polynomial_expression_bound_map_of_monomials {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (Pol_101 S fun _ : ι => m + 1) →ₐ[S] Pol_101 S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) (Q :
    IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) :
    Pol_101 S fun _ : ι => m + 1 := ev K _ (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x + exists_universal_support_polynomial p _ S) Q

def polynomial_jet_compatibility {ι κ S : Type} [Fintype κ] [CommRing S] (x : WittCoordinateLift p ι S) (J : ι → κ → S)
    (x' : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)) : Prop :=
        ∀ v : RelationTerm fun _ : ι => m + 1, UniformSectionFrameBounds p m (relation_term_weight_2 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - polynomial_expression_bound_map_of_monomials p m J (X v))

def witt_jacobian_condition_1 (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', polynomial_jet_compatibility p m x J x' ∧ ∀ f : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι, ev K _ x f = 0
        →
        UniformSectionFrameBounds p m t (ev K _ x' f)

def complement_jacobian {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def mem_witt_ideal_saturation (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p
      (fun _ : σ ⊕ ν => m + 1) K) (complement_jacobian ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ weighted_polynomial_submodule_1 p (fun _ : ν => m + 1) K 1 θ})

def polynomial_exponent_bound (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ weight_filtration_1 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : WittCoordinateLift p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, IntegralPolynomialModel.witt_congruent (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def exponent_vector_bound {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def witt_model_degree_condition (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, exists_ring_maps_with_nilpotent_images p a l ≤ (D + 1) * p ^ m) ∧ mem_witt_ideal_saturation p m K ρ θ Q ∧
    ∀ e ε N, exponent_vector_bound p D W e ε N → polynomial_exponent_bound p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def polynomial_atlas_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
      (fun b => Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def number_field_differential_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def period_index_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin s) K) s m, (∀ v, weighted_polynomial_relation_1
      (IntegralPolynomialModel.prime_local_pole_data p) (IntegralPolynomialModel.prime_local_pole_data p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * IntegralPolynomialModel.prime_local_pole_data p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : WittCoordinateLift p (Fin s) A) (v : Fin s × Fin m),
      (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * IntegralPolynomialModel.prime_local_pole_data p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def fraction_generator_mv_polynomial_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, witt_model_degree_condition p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def polynomial_relation_condition_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) (x : WittCoordinateLift p ι S) (J : ι → κ → S)
      (x' : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)) (w : ℕ),
  UniformSectionFrameBounds p m w (shift p m x Q) → polynomial_jet_compatibility p m x J x' →
    UniformSectionFrameBounds p m w (ev K _ x' Q) ∧ weighted_sum_on_count_fibre p m w (ev K _ x' Q) = polynomial_expression_bound_map_of_monomials p m J (weighted_sum_on_count_fibre p m w (shift p m x Q))

def polynomial_family_hypothesis_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : WittCoordinateLift p ι S) (J : ι → κ → S), (polynomial_jet_compatibility p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * exists_universal_support_polynomial p (fun _ : κ => m + 1) S k) ∧
    ∀ x', polynomial_jet_compatibility p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      polynomial_jet_compatibility p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def polynomial_frame_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : WittCoordinateLift p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, IntegralPolynomialModel.witt_congruent (m + 1) (eval x (ρ i)) 0) →
  polynomial_coordinate_family_condition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', polynomial_jet_compatibility p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        UniformSectionFrameBounds p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def polynomial_substitution_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : WittCoordinateLift p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, IntegralPolynomialModel.witt_congruent (m + 1) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (ρ i)) 0) →
  polynomial_coordinate_family_condition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    witt_jacobian_condition_1 p m K x J

def fraction_generator_specialization_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) (x : WittCoordinateLift
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  UniformSectionFrameBounds p m w (shift p m x Q) → witt_jacobian_condition_1 p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), polynomial_expression_bound_map_of_monomials p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((weighted_sum_on_count_fibre p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          polynomial_expression_bound_map_of_monomials p m ν ((weighted_sum_on_count_fibre p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def witt_support_weight_lower_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (σ ⊕ ν)) (x
      : WittCoordinateLift p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), mem_witt_ideal_saturation p m K ρ θ Q →
      (∀ i, IntegralPolynomialModel.witt_congruent (m + 1) (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (ρ i)) 0) →
  (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    UniformSectionFrameBounds p m w (shift p m x Q) → ∀ I ∈ (polynomial_expression_bound_map_of_monomials p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (weighted_sum_on_count_fibre p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          exists_ring_maps_with_nilpotent_images p I (.inr k)

def derivation_finset_family_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : Pol_101 S fun _ : Fin n => m + 1)
  (I : Mat_100 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (exists_ring_maps_with_nilpotent_images p I') ≤ toLex (exists_ring_maps_with_nilpotent_images p I)) →
  (∀ i j, j < i → a i j = 0) → (polynomial_expression_bound_map_of_monomials p m a P).coeff I = (∏ i, a i i ^ exists_ring_maps_with_nilpotent_images p I i) * P.coeff I

def mv_polynomial_relation_lifting_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : Mat_100
      fun _ : μ => m + 1),
  polynomial_exponent_bound p m K Q D k e ε N → finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ →
    ∃ R ∈ weight_filtration_1 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : WittCoordinateLift p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      UniformSectionFrameBounds p m w (shift p m x Q) → Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (polynomial_expression_bound_map_of_monomials p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (weighted_sum_on_count_fibre p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev PolynomialVariable (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def InvariantSpanningFamily {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def mv_polynomial_criterion_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) (σ ⊕
      Fin r))
  (x : WittCoordinateLift p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), witt_model_degree_condition p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (ρ i) = 0) → (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (complement_jacobian ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (witt_jacobian_condition_1 p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ weight_filtration_1 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), exponent_vector_bound p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ weight_filtration_1 p (fun _ : PolynomialVariable (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : WittCoordinateLift p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := WittCoordinateLift.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          InvariantSpanningFamily (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def monomial_weight_sum_inequality (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) ≤
        4 * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
          (fun b => Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def prime_characteristic_field_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m),
    (∀ N, weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) N Q →
        weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) N (IntegralPolynomialModel.variable_substitution p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (IntegralPolynomialModel.variable_substitution p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (IntegralPolynomialModel.variable_substitution p R m e i₀ Q) =
          eval₂ f (fun v => ((IntegralPolynomialModel.witt_of_head_tail p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else IntegralPolynomialModel.witt_of_head_tail p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def differential_condition_of_prime_polynomials : Prop := (∀ (p : ℕ) [Fact p.Prime], monomial_weight_sum_inequality p) → polynomial_atlas_condition_2 → number_field_differential_condition_4
def polynomial_evaluation_condition_39 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  prime_characteristic_field_condition p K ∧ IntegralPolynomialModel.matrix_action_condition_1 p K ∧ IntegralPolynomialModel.polynomial_order_transfer p K ∧
      IntegralPolynomialModel.scalar_extension_condition_2 p K) → number_field_differential_condition_4 →
  period_index_condition → fraction_generator_mv_polynomial_condition
def polynomial_frame_of_family : Prop := polynomial_family_hypothesis_2 → polynomial_frame_condition
def substitution_condition_of_polynomial_frame : Prop := polynomial_frame_condition → polynomial_substitution_condition_2
def witt_coordinate_ring_condition : Prop := polynomial_family_hypothesis_2 → polynomial_relation_condition_13 → fraction_generator_specialization_condition
def multivariate_relation_property_1 : Prop := polynomial_family_hypothesis_2 → polynomial_relation_condition_13 → polynomial_frame_condition → witt_support_weight_lower_bound
def polynomial_lifting_of_family_and_relations : Prop := polynomial_family_hypothesis_2 → polynomial_relation_condition_13 → mv_polynomial_relation_lifting_condition
def polynomial_criterion_of_specialization_and_lift : Prop := fraction_generator_specialization_condition → witt_support_weight_lower_bound → derivation_finset_family_compatibility → mv_polynomial_relation_lifting_condition →
    mv_polynomial_criterion_2

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
