module
public import P.PolynomialLocalCondition_M36394

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V (eval_nested_mv_polynomial)

def eval_specialize_eq_map_nested_eval : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (eval_nested_mv_polynomial c x g)

def witt_denominator_ne_zero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n → (eval x den).coeff 0 ≠ 0 →
    sum_coordinate_data p K n (β := β) den ≠ 0

def number_field_polynomial_condition_126 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (γ α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (τ : parameter_index_type α β μ → ℝ)
    (γ' t s : ℝ) (h_loc_3605 : ℕ → ℝ) (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (x : parameter_index_type α β μ → 𝓞 F)
    (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
    (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) →
    (∀ i, (specialize (ϕ i ∘ c) den).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, weighted_witt_fraction_bound p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (specialize (ϕ i ∘ c) den) (fun l => specialize (ϕ i ∘ c) (num l)) e u
      (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ h_loc_3605 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤
      h_loc_3605 (j + 1)) →
    (∀ Q ∈ null (ι := parameter_index_type α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k'
        (fun q => eval₂ ((WittVector.map C).comp (ϕ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2))
          (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1))
        (fun q => τ q.1) h_loc_3605
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else G (j - 1))) (d + 1),
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun q => ϕ q.2 (x q.1)) Q = 0) →
    (p : ℤ) ∣ Algebra.norm ℤ (x (.inr (.inl 1)) * eval_nested_mv_polynomial c (fun l => x (.inl (.inl l))) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det)

def arithmetic_polynomial_bound_47 : Prop :=
  number_field_polynomial_condition_177 → constant_coeff_ne_zero_of_norm_not_dvd → local_number_field_polynomial_bound → eval_specialize_eq_map_nested_eval → number_field_polynomial_condition_126

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
