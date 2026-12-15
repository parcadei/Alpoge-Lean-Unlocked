module

public import P.NumberFieldCoordinateConditions_M57404

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {X local_valuation_ring : Type} [Fintype X] [Fintype local_valuation_ring]

def finite_encoding_bound {D : Type} [Fintype D] (𝒜 : PeriodDomainRepresentation) (c nR N : ℕ) (en : D → Bool → local_valuation_ring → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → local_valuation_ring → (R → F) → ℕ) (scaled_pair_sum : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData), card R ≤ nR ∧
    finite_matrix_family_condition 𝒜.P 𝒜.k 𝒜.f scaled_pair_sum V ∧
    RationalBoxApproximation 𝒜 c N (Num_100 𝒜.σ₁ scaled_pair_sum) V (fun ω (a : X → Λ → 𝒜.W) => algebraic_independent_of_adjoin_eq_top (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, fin_orthonormal_basis 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, Num_100 𝒜.σ₁ scaled_pair_sum ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def ClosedProjectiveEmbedding (𝒜 : PeriodDomainRepresentation) (c : ℕ) (D : Type) [Fintype D] (nR N K log_growth_bound_1 s : ℕ) (measure_element Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ measure_element ∧ mem_valuation_relation_of_basis_power log_growth_bound_1 s π ∧ finite_encoding_bound 𝒜 c nR N (valuation_bound_polynomial_eval π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def block_corner_index (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def binary_row_index (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev finite_family_type (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (binary_row_index row s) → W) → DifferentialHeightData
def finite_monomial_condition {W : Type} [Fintype W] (D j : ℕ) (p : MonomialParameters) (A : finite_family_type W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → DifferentialHeightData,
    (∀ x, IndicatorDecomposition D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (block_corner_index row side p.1) p.2) θ)
def commutator_eq_pairing_smul (𝓕 : GradedEtaleSubstitutionSystem) (p : MonomialParameters) (j : ℕ) : Prop :=
  ∃ A : finite_family_type 𝓕.W, finite_monomial_condition 𝓕.D j p A ∧ ∀ row s side, 𝓕.EtaleSolution (j + 1) _ (A row s side)

def support_complexity_bound (h β ld : ℕ) (s : finite_support_data) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev finite_family_index_3 (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : finite_support_data, H → (Bool × Fin β ⊕ (Bool × G) × Fin (support_complexity_bound (card H) β ld s) → W) → DifferentialHeightData
def monomial_family_condition {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : MonomialParameters) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : finite_family_index_3 W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, IndicatorDecomposition D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (support_complexity_bound (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def finite_permutation_bound (𝓕 : GradedEtaleSubstitutionSystem) (p : MonomialParameters) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : finite_family_index_3 𝓕.W H G β ld, monomial_family_condition 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.EtaleSolution (j + 1) _ (A s v)
def action_endpoint {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def SubspaceDivisorData {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : EtaleSubstitutionSystem) (Λ : Type) (cl h_loc_25144 : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → DifferentialHeightData,
      LieRepresentationData (c * (card J + 1)) (action_endpoint f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, algebraic_independent_of_adjoin_eq_top (∀ j, x (a j) (cl j) = x (b j) (h_loc_25144 j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, algebraic_independent_of_adjoin_eq_top (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def exists_permutation_family : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (modular_matrix_space k), SubspaceDivisorData f₁ d β ld lam

def PeriodDomainRepresentation.CubicSplittingHeightData (𝒜 : PeriodDomainRepresentation) (hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def orbit_approximation (hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : PeriodDomainRepresentation) nR N K log_growth_bound_1 s (B : ℕ) (measure_element Φ : ℝ), 𝒜.AffineRelationSystem → 𝒜.CubicSplittingHeightData hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * log_growth_bound_1 < 2 ^ s → measure_element ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.hom_100 c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ measure_element → ClosedProjectiveEmbedding 𝒜 c D nR N K log_growth_bound_1 (s + f) measure_element Φ →
    ClosedProjectiveEmbedding (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * log_growth_bound_1) s (w * measure_element) (l * Φ + c' * measure_element ^ 2)
def WeightFiltrationSplitting (hyp : GradedEtaleSubstitutionSystem → MonomialParameters → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : PeriodDomainRepresentation) (nR N K log_growth_bound_1 s B : ℕ), 𝒜.AffineRelationSystem → 𝒜.CubicSplittingHeightData hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * log_growth_bound_1 < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → ClosedProjectiveEmbedding 𝒜 0 D nR N K log_growth_bound_1 (s + f * I) B (B ^ 2) →
    ∃ Γ : BlockMatrixModel (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      ClosedProjectiveEmbedding { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * log_growth_bound_1) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def valuation_growth_principle : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (modular_matrix_space k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    WeightFiltrationSplitting (fun 𝓕 p j => commutator_eq_pairing_smul 𝓕 p j ∧ finite_permutation_bound 𝓕 p j fl β ld) D c f e

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
