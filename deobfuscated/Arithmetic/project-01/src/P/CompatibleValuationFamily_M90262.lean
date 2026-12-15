import Mathlib
import P.SmallParameterValuation_M38332
import P.ArithmeticAction_M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H

open Metric Finset

noncomputable section

def pow_smul_mem_filtration (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def CompatibleValuationFamily (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def supported_multiindices (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def RationalShadowApproximation (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  pow_smul_mem_filtration (x u) β * ∏ k, τ u k ^ a k

def evaluation_subspace {n : ℕ} (τ : ℂ → Fin n → ℂ) (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (Adj_101 → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : Adj_101 => mono τ x β a (u : ℂ)}

def binary_matrix_block (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def is_congruence_matrix (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def finite_derivation_condition {n : ℕ} (τ : ℂ → Fin n → ℂ) (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : Adj_101 → ℂ, p ∈ evaluation_subspace τ Adj_101 x 1 1 S' ∧ p' ∈ evaluation_subspace τ Adj_101 x 1 1 S' ∧
    p'' ∈ evaluation_subspace τ Adj_101 x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : Adj_101, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def evaluation_pair_mem_relation {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev differential_index_type (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev indexed_polynomial_data_2 (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(supported_multiindices J d)

def indexed_monomial_sum_vanishes_on (z δ' : ℕ) (c : (J' : differential_index_type (z - 1)) → ℂ → indexed_polynomial_data_2 J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : differential_index_type (z - 1), ∀ u ∈ U, ∑ α : indexed_polynomial_data_2 J'.1 δ', c J' u α * pow_smul_mem_filtration (x u) α.1 = 0

def analytic_coordinate_change {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def weighted_phase_monomial (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def precision_threshold (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def approximation_threshold_1 (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * precision_threshold ε - 1
def approximation_order (δ' : ℕ) (ε : ℝ) : ℕ := 8 * approximation_threshold_1 δ' ε

def coordinate_comparison_set {n : ℕ} (P : FinitePadicDifferentialData n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    mobius_relation g (P.β u i) (P.β u k) ∧ mobius_relation g' (P.β u i') (P.β u k') ∧
      (i = k → is_congruence_matrix g) ∧ (i' = k' → is_congruence_matrix g')}

def omega_injective_on_bounded_indices : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def compatible_valuation_family_card_bound : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (CompatibleValuationFamily y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def differential_polynomial_independence : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (supported_multiindices J (8 * E)).card

def is_locally_admissible : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    RationalShadowApproximation z δ (Adj_101 : Set ℂ) x → Module.finrank ℂ (evaluation_subspace τ Adj_101 x D 0 ∅) ≤ (CompatibleValuationFamily z δ D).card

def differential_polynomial_relation_2 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), finite_derivation_condition τ Adj_101 x S' v →
      Module.finrank ℂ (evaluation_subspace τ Adj_101 x D E (insert v S')) ≤
        2 * Module.finrank ℂ (evaluation_subspace τ Adj_101 x (D + E) (2 * E) S')

def differential_polynomial_estimate : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ Adj_101, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ Adj_101, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ Adj_101, τ u k = w) →
      finite_derivation_condition τ Adj_101 x S' v

def valuation_absolute_value_bound_2 : Prop :=
  ∀ (n : ℕ) (P : FinitePadicDifferentialData n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (Adj_101 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (Adj_101 : Set ℂ) ⊆ matrix_point_compatibility →
    (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block 0 (x u))) →
    (i' = k' → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → RationalShadowApproximation z δ (Adj_101 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (evaluation_pair_mem_relation S i k i' k') ℂ,
        (∃ α ∈ supported_multiindices J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ Adj_101, ∑ α ∈ supported_multiindices J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : evaluation_pair_mem_relation S i k i' k' => P.β u s) (Q α) * pow_smul_mem_filtration (x u) α = 0

def polynomial_descent_property : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ h_loc_7310 : ℝ, 1 ≤ Λ ∧ 0 < h_loc_7310 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : differential_index_type (z - 1)) → ℂ → indexed_polynomial_data_2 J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : differential_index_type (z - 1)) → ℂ → indexed_polynomial_data_2 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : differential_index_type (z - 1), Fintype.card (indexed_polynomial_data_2 J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → indexed_monomial_sum_vanishes_on z δ' c x U → analytic_coordinate_change c r η U t ch →
      r ≤ h_loc_7310 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 h_loc_7310)) ∧
              (∀ w ∈ ball (0 : ℂ) h_loc_7310, ∑ γ ∈ CompatibleValuationFamily (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖weighted_phase_monomial x lam u β - ∑ γ ∈ CompatibleValuationFamily (z - 2) δ' D, φ γ (t u) * weighted_phase_monomial x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def binary_polynomial_absolute_value_condition : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ h_loc_7310 : ℝ, 0 < h_loc_7310 ∧ ∃ adjoint_relation_of_local_coordinates : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : differential_index_type (z - 1)) → ℂ → indexed_polynomial_data_2 J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : differential_index_type (z - 1)) → ℂ → indexed_polynomial_data_2 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : differential_index_type (z - 1), Fintype.card (indexed_polynomial_data_2 J'.1 δ') ≤ m) → adjoint_relation_of_local_coordinates ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → indexed_monomial_sum_vanishes_on z δ' c x U →
      analytic_coordinate_change c (h_loc_7310 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (approximation_order δ' ε : ℝ) + 2))) U t ch →
        RationalShadowApproximation (z - 1) (approximation_order δ' ε) U x

def polynomial_differential_condition_17 : Prop :=
  ∀ (n : ℕ) (P : FinitePadicDifferentialData n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → mobius_relation g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def differential_polynomial_condition_22 : Prop :=
  ∀ (n : ℕ) (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            mobius_relation g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_congruence_matrix g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            mobius_relation g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_congruence_matrix g)}.ncard : ℝ) ≤ C

def polynomial_derivative_bound : Prop :=
  ∀ (n : ℕ) (P : FinitePadicDifferentialData n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k₀ = w) → Indep P (evaluation_pair_mem_relation S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (coordinate_comparison_set P i k i' k' X).Finite ∧ ((coordinate_comparison_set P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem admissible_family_iff_exists_parameters {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    AdmissiblePolynomialFamily c r η U ↔ ∃ t ch, analytic_coordinate_change c r η U t ch := Iff.rfl

theorem rational_shadow_approximation_empty (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : RationalShadowApproximation z δ ∅ x := by
  intro J blo_104
  have eva_108 : J.Nonempty := by
    rw [← Finset.card_pos, blo_104]; omega
  obtain ⟨j, hj⟩ := eva_108
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem rational_shadow_of_large_dimension (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : RationalShadowApproximation z δ U x := by
  intro J blo_104
  have := J.card_le_univ
  simp at this
  omega

theorem supported_multiindices_nonempty (J : Finset (Fin 8)) (blo_104 : J.Nonempty) (E : ℕ) :
    (supported_multiindices J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := blo_104
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [supported_multiindices, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : binary_matrix_block 1 x 1 0 = x 6 := rfl

end

end EllipticFunctionArithmetic.H
