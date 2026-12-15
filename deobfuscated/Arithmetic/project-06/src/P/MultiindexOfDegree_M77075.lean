module
public import P.InvariantFamilyPolynomialBounds_M48614
public import P.MapEvalNestedMvPolynomial_M31305
public import P.ExistsBoundedPrincipalMultiple_M54734

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.is_adapted_family.ArithmeticSpecialization_2
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

abbrev multiindex_of_degree (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (multiindex_of_degree σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (multiindex_of_degree σ κ) := Fintype.ofFinite _

def parameter_polynomial_size_condition (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (N : ℕ) : Prop :=
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, lie_hom_of_commutator (c g) ≤ L) →
    (∀ a, lie_hom_of_commutator ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, lie_hom_of_commutator (x l) ≤ L) → lie_hom_of_commutator (eval_nested_mv_polynomial c x f) ≤ N * L

def uniform_interpolation_bound (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, lie_hom_of_commutator (y i) ≤ Y) → L + Y + C * number_field_log_bound F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * number_field_log_bound F ∧
      lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ lie_hom_of_commutator (v b i) ≤ 2 * Real.log w

def auxiliary_parameter_condition (d N n k a a' κ E c₀ : ℕ) (Γ : ℕ → ℕ) (k₀ : ℕ) : Prop :=
  ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, weighted_witt_fraction_bound p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : WittCoordinateLift p (parameter_index_type α β μ × Fin d) K,
      (∀ Q ∈ null (ι := parameter_index_type α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) K (l, q.2))
          (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def finite_polynomial_system_condition (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    number_field_log_bound F ≤ ρ * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def rational_substitution_bound {γ α β σ : Type} [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def number_field_polynomial_condition_148 : Prop := integer_log_size_infinite_place_laws → witt_variable_renaming_condition →
  ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r : ℝ), 0 < n → 0 < r →
  ∀ (N₀ c₀ k₀ k' : ℕ) (C ρ' ρ : ℝ) (h_loc_24430 : β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ → ℕ) (Γ : ℕ → ℕ),
    parameter_polynomial_size_condition γ α den N₀ →
    (∀ q, parameter_polynomial_size_condition γ (parameter_index_type α β (multiindex_of_degree σ κ)) (auxiliary_relation_polynomials den num e u a E Subtype.val q) (h_loc_24430 q)) →
    uniform_interpolation_bound d (multiindex_of_degree σ κ) C →
    auxiliary_parameter_condition d N₀ n k a a' κ E c₀ Γ k₀ →
    (let W₀ : ℝ := r + κ * k + |C| + 1
     let ModularBranchData : ℝ := N₀ * (k + 1) + 2 * d
     let T : ℝ := k + a * k + (d + 1 + E) * ModularBranchData + 2 * W₀
     let K₁ : ℝ := k + d * (2 * ModularBranchData + W₀ + card (multiindex_of_degree σ κ) * W₀ + (card (multiindex_of_degree σ κ)).factorial)
     (∀ j, c₀ * T + 1 + a' * W₀ + d * a' * W₀ + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
     k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j + ∑ q, h_loc_24430 q + ⌈K₁⌉₊ ≤ k') →
    0 < ρ' → finite_polynomial_system_condition d (parameter_index_type α β (multiindex_of_degree σ κ))
      (β ⊕ Bool ⊕ multiindex_of_degree σ κ × multiindex_of_degree σ κ) n (d + 1) k' ρ' →
    0 < ρ → ρ ≤ 1 → ρ ≤ r / (4 * (|C| + 1)) → ρ ≤ 1 / (8 * E * d ^ 2 + 1) → ρ ≤ ρ' / (∑ q, h_loc_24430 q + 1) →
    rational_substitution_bound den num e u n k d a a' κ E r ρ

def number_field_polynomial_estimate_21 : Prop :=
  ∀ (γ α β σ : Type) (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E κ g : ℕ), Bounded_1 g den → (∀ l, Bounded_1 g (num l)) → a + E + κ ≤ g →
    ∀ q, Bounded_1 (g + 2) (auxiliary_relation_polynomials den num e u a E (Subtype.val : multiindex_of_degree σ κ → σ →₀ ℕ) q)

def arithmetic_polynomial_bound_8 : Prop :=
  ∀ (σ : Type) [Fintype σ] (κ : ℕ), card (multiindex_of_degree σ κ) ≤ (κ + 1) ^ card σ

def arithmetic_polynomial_criterion_2 : Prop :=
  ∀ (A W r : ℝ) (d b : ℕ), 0 ≤ A → 0 ≤ W → 0 < r → A ≤ b → W ≤ b → d ≤ b → 1 ≤ b * r →
    ∃ Γ : ℕ → ℕ, (∀ j, A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
      ∀ j, Γ j ≤ (6 * b ^ 3 + 2) ^ (j + 1)

def multivariate_field_equation : Prop := number_field_polynomial_condition_148 → number_field_polynomial_estimate_21 → arithmetic_polynomial_bound_8 → arithmetic_polynomial_criterion_2 →
  w_arith.V.EffectiveForm_1.FiniteIndexData.polynomial_criterion_of_finite_index_lift

end w_arith.Variants_1.residue_model_polynomial_vector_condition.FiniteIndexData
