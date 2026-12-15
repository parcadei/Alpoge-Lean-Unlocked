module
public import P.SemilinearDegreeTransfer_M90914

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

def relation_term_weight_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : RelationTerm dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def eval_witt_bivariate (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (Pol_101 K (block_index r m)) :=
  eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (binary_witt_lift_1 p K r m) G

def witt_block_coordinate {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (Pol_101 K (block_index r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator - WittVector.map C (θ w) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform)

end

def eval_polynomial_on_witt_lifts (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (x e : WittCoordinateLift p (Fin 2) S) : S :=
  ∑ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
    ev K (exponent_vector 2 (m + 1)) x (D p K I P) * ev K (exponent_vector 2 (m + 1)) e (monomial I 1)

def polynomial_system_vanishing_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (N : ℕ), P ∈ witt_family_submodule p K m θ R l T s →
    weightedHomogeneousComponent (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N P ∈ witt_family_submodule p K m θ R l T s

def witt_homogeneous_scaling_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : WittCoordinateLift p ι S) (c : S) (N : ℕ) (P : Pol_101 K dep), P.IsWeightedHomogeneous (relation_term_weight_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def witt_atlas_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (Pol_101 K dep)), ∃ w : WittVector p (Pol_101 K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : RelationTerm dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def polynomial_relation_hypothesis_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (Pol_101 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ weight_filtration_1 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ weight_filtration_1 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ weight_filtration_1 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : Pol_101 K dep) (lam : ℝ), 0 ≤ lam → c ∈ weight_filtration_1 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ weight_filtration_1 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* Pol_101 K dep) c).coeff j ∈ weight_filtration_1 p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (exists_universal_support_polynomial p dep K l).coeff j ∈ weight_filtration_1 p dep K ω (ω l * p ^ j / p ^ m)

def polynomial_substitution_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : WittCoordinateLift p (Fin n) (Pol_101 K dep)) (Λ D' : ℝ) (Q : Pol_101 K (exponent_vector n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ weight_filtration_1 p _ K 1 D' →
    ev K (exponent_vector n (m + 1)) x Q ∈ weight_filtration_1 p dep K ω (Λ * D')

def block_power_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (I : Mat_100 (exponent_vector 2 (m + 1))) (y : SevenIndexConstraint r) (L U : WittVector p (Pol_101 K (block_index r m)))
    (N : ℕ), P ∈ witt_weight_submodule_1 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (U.coeff j).vars) →
    ∃ R : Pol_101 K (block_index r m),
      ev K (exponent_vector 2 (m + 1)) ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] (D p K I P) =
        idempotent_block_polynomial p K r m y ^ N * R

def mv_polynomial_coordinate_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) (N : ℕ) (Q R : Pol_101 K (block_index r m))
    (ω : SevenIndexConstraint r → ℝ) (γ : ℝ), Q = idempotent_block_polynomial p K r m y ^ N * R → Q ∈ weight_filtration_1 p (block_index r m) K ω γ →
    R ∈ weight_filtration_1 p (block_index r m) K ω (γ - N * ω y)

def product_of_powers_dvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → SevenIndexConstraint r) (N : Fin n → ℕ)
    (Q : Pol_101 K (block_index r m)), Function.Injective y → (∀ j, ∃ R, Q = idempotent_block_polynomial p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, idempotent_block_polynomial p K r m (y j) ^ N j) * R

def weighted_filtration_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : Pol_101 K (exponent_vector 2 (m + 1))) (x : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)))
    (w : WittVector p (Pol_101 K (block_index r m))) (D' Λ Γ : ℝ),
    P ∈ weight_filtration_1 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w]) P -
        eval_polynomial_on_witt_lifts p K m P x ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ) * D')

def polynomial_degree_bound_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (Pol_101 K (block_index r m))),
    WittVector.truncate (m + 1) (witt_block_coordinate p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) +
          eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def multivariate_elimination_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (Pol_101 K (block_index r m))) (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (witt_block_coordinate p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform).coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w).coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m)) →
    (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (binary_witt_lift_1 p K r m) P -
        ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          eval_polynomial_on_witt_lifts p K m P
            ![WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w]
            ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def multivariate_polynomial_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (y : SevenIndexConstraint r) (L U : WittVector p (Pol_101 K (block_index r m)))
    (E' : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) (N : ℕ), P ∈ witt_weight_submodule_1 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (U.coeff j).vars) →
    ∃ R, eval_polynomial_on_witt_lifts p K m P ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] E' = idempotent_block_polynomial p K r m y ^ N * R

def polynomial_expansion_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (x e : WittCoordinateLift p (Fin 2) (Pol_101 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ weight_filtration_1 p _ K 1 D' → eval_polynomial_on_witt_lifts p K m P x e ∈ weight_filtration_1 p dep K ω (Λ * D')

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
