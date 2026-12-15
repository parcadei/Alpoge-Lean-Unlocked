import P.TwiceDegreeSqMulExpLogDiscriminant_M92201

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def mv_polynomial_system_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : Pol_101 K (fun _ : ν => n) →ₐ[K] Pol_101 K (fun _ : ν' => n)) (r : WittCoordinateLift p κ (Pol_101 K fun _ : ν => n))
    (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 K fun _ : ν => n) (U' : ℕ → φ → Pol_101 K fun _ : ν' => n),
    (weight_filtration_1 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_filtration_1 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weight_filtration_1 p (fun _ : ν => n) K 1 k ⊓ weight_filtration_1 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : ν' => n) K 1 k' ⊓ weight_filtration_1 p (fun _ : ν' => n) K τ' (γ' j)) →
    (associated_submodule_2 p K n k r).map ψ.toLinearMap ≤ associated_submodule_2 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weight_filtration_1 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ associated_submodule_2 p K n k' r') * weight_filtration_1 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def polynomial_dependence_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weight_filtration_1 p (fun _ : ι => n) K ω γ).map (rename_polynomial_variables K n f).toLinearMap ≤ weight_filtration_1 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (weighted_polynomial_submodule_1 p (fun _ : ι => n) K ω γ).map (rename_polynomial_variables K n f).toLinearMap ≤ weighted_polynomial_submodule_1 p (fun _ : ι' => n) K ω' (c * γ)

def ev_rename_polynomial_variables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : WittCoordinateLift p ι' S) (G : Pol_101 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (rename_polynomial_variables K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def polynomial_system_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    rename_polynomial_variables K n f (disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (X l)) = disjoint_average_norm_dist_bounds p (fun _ : ι' => n) K (X (f l))

def polynomial_system_coefficient_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (witt_vector_ring p)),
    eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι' => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (rename f P) =
      WittVector.map (rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n f).toRingHom
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) P)

def mv_polynomial_system_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (rename_polynomial_variables K n f).toRingHom (r i)) →
    (associated_submodule_2 p K n k r).map (rename_polynomial_variables K n f).toLinearMap ≤ associated_submodule_2 p K n k' r'

def polynomial_ideal_product_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n)) (i : κ)
    (m : witt_vector_ring p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (C m * X a - X b * X c) →
    Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X a) ^ g} *
        weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ≤
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X b) ^ g} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' r) * weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k'

def polynomial_system_specialization_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → witt_vector_ring p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    witt_polynomial_weight_condition p n s k' (augmented_coordinates_1 z U V) (extend_polynomial_family ρ u m) (sequence_windows u s) g (level_weight_1 τ) (fun j => γ j / 2) →
    witt_polynomial_weight_condition p n s k z ρ u g τ γ

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
