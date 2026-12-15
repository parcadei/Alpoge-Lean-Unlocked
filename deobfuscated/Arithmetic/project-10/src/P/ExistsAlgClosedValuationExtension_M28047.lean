module
public import P.IndependentTriple_M16869

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def witt_coordinate_system (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    WittCoordinateLift p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) K (l, q.2))
    (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1)

def exists_alg_closed_valuation_extension (G : ℕ → ℕ) : ℕ → Unit → AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) := fun j _ =>
  (∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def exp_bound_of_based_comparison (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : parameter_index_type α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d)) :=
  null (ι := parameter_index_type α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (witt_coordinate_system p K n den num e u a E mon) (fun q => τ q.1) γ (exists_alg_closed_valuation_extension p K n G) j

def integral_model_variable (j : Fin 4) (i : Fin d) : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inl j) : parameter_index_type α β μ), i))

def denominator_coordinate (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) K ((.inl (.inl l) : parameter_index_type α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def renamed_polynomial_coordinate (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  disjoint_average_norm_dist_bounds p _ K (rename (fun s => ((.inl (.inl (e s)) : parameter_index_type α β μ), i)) h)

def witt_coordinate_data (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  ∏ i, (integral_model_variable (β := β) (μ := μ) p K n 1 i * denominator_coordinate (β := β) (μ := μ) p K n den i) ^ E

def parameter_coordinate_1 [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inr (b, j, true))) : parameter_index_type α β μ), i))

def indexed_analytic_coordinates [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : AnalyticCoordinateData K n (parameter_index_type α β μ × Fin d) :=
  witt_coordinate_data (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (parameter_coordinate_1 (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, integral_model_variable (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def polynomial_measure_condition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ associated_submodule_2 p K n k r

def witt_relation_pullback_inclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    integral_model_variable (β := β) (μ := μ) p K n 1 i - integral_model_variable (β := β) (μ := μ) p K n 0 i * denominator_coordinate (β := β) (μ := μ) p K n den i ∈
        associated_submodule_2 p K n k (witt_coordinate_system p K n den num e u a E mon) ∧
    integral_model_variable (β := β) (μ := μ) p K n 2 i -
        disjoint_average_norm_dist_bounds p _ K (X ((.inl (.inl u) : parameter_index_type α β μ), i)) ^ a * integral_model_variable (β := β) (μ := μ) p K n 1 i ^ E ∈
        associated_submodule_2 p K n k (witt_coordinate_system p K n den num e u a E mon) ∧
    (∀ b j, disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inr (b, j, true))) : parameter_index_type α β μ), i)) -
        (disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inl b)) : parameter_index_type α β μ), i)) *
            renamed_polynomial_coordinate (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          integral_model_variable (β := β) (μ := μ) p K n 3 i * disjoint_average_norm_dist_bounds p _ K (X ((.inr (.inr (.inr (b, j, false))) : parameter_index_type α β μ), i))) ∈
        associated_submodule_2 p K n k (witt_coordinate_system p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (associated_submodule_2 p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap ≤
      associated_submodule_2 p K n k (witt_coordinate_system p K n den num e u a E mon)

def witt_power_mem_filtered_product : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : parameter_index_type α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, weighted_witt_fraction_bound p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      witt_coordinate_data (β := β) (μ := μ) p K n den E * ∏ i, renamed_polynomial_coordinate (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (exp_bound_of_based_comparison p K n k' den num e u a E mon τ γ G 1 ⊔ associated_submodule_2 p K n k' (witt_coordinate_system p K n den num e u a E mon)) *
          weight_filtration_1 p _ K 1 c₁

def is_univariate_restriction : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : parameter_index_type α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    witt_coordinate_data (β := β) (μ := μ) p K n den E * ∏ i, renamed_polynomial_coordinate (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (exp_bound_of_based_comparison p K n k' den num e u a E mon τ γ G 1 ⊔ associated_submodule_2 p K n k' (witt_coordinate_system p K n den num e u a E mon)) *
        weight_filtration_1 p _ K 1 c₁ →
    ∀ b : Fin d → μ, indexed_analytic_coordinates (β := β) p K n den mon h a' E G b ∈ exp_bound_of_based_comparison p K n k' den num e u a E mon τ γ G (d + 1)

def exists_nonzero_indexed_coordinate_eval : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : WittCoordinateLift p (parameter_index_type α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (indexed_analytic_coordinates (β := β) p K n den mon h a' E G b) ≠ 0

def polynomial_substitution_of_growth_and_measure : Prop := GrowthDualityHypotheses → polynomial_measure_condition_6 → witt_relation_pullback_inclusion
def polynomial_evaluation_of_growth_and_substitution : Prop := GrowthDualityHypotheses → witt_relation_pullback_inclusion → witt_power_mem_filtered_product
def univariate_restriction_of_faltings_and_subst : Prop := faltings_coset_bound_2 → witt_relation_pullback_inclusion → is_univariate_restriction

theorem specialization_of_descent (h_arg_10425 : polynomial_measure_condition_6) (prime_measure_data_1 : polynomial_substitution_of_growth_and_measure) (one : polynomial_evaluation_of_growth_and_substitution)
    (descend : univariate_restriction_of_faltings_and_subst) (last : exists_nonzero_indexed_coordinate_eval) : arithmetic_polynomial_system_1 := by
  intro growth_duality_hypotheses_of_size_bounds exists_supported_symplectic_reduction d N n k a a' κ E hn
  have hb := prime_measure_data_1 growth_duality_hypotheses_of_size_bounds h_arg_10425
  obtain ⟨c₁, hc₁⟩ := one growth_duality_hypotheses_of_size_bounds hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend exists_supported_symplectic_reduction hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_monic_17 hsurj hτ hs h_loc_5765 h_ne_zero_669
    hγ x hx => ?_⟩
  by_contra eva_108
  push Not at eva_108
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ h_loc_5765 h_ne_zero_669
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn h_monic_17 hsurj hh eva_108
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden h_monic_17 hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
