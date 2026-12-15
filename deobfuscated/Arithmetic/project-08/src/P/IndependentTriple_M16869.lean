module
public import P.CommonFormallyEtaleHypersurfaceChart_M67441
public import P.AnalyticCoordinateData_M99312
public import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def weighted_witt_fraction_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (AnalyticCoordinateData K n (α ⊕ β)), 𝒳 ≤ weight_filtration_1 p _ K 1 k ∧ 𝒳 ≤ weight_filtration_1 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 k, sum_coordinate_data p K n den ^ E * (Q - left_coordinate_data p K n u ^ a * B) ∈
      associated_submodule_2 p K n k (rel p K n den num) * weight_filtration_1 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      sum_coordinate_data p K n den ^ E * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ associated_submodule_2 p K n k (rel p K n den num)) * weight_filtration_1 p _ K 1 k

def witt_homogeneous_certificate (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → AnalyticCoordinateData K n (α ⊕ β)) (A : Fin m → AnalyticCoordinateData K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weight_filtration_1 p _ K τ γ ∧ P i ∈ weight_filtration_1 p _ K 1 k ∧ R i ∈ weight_filtration_1 p _ K 1 k ∧ A i ∈ weight_filtration_1 p _ K 1 k ∧
      flag_vanishing_condition p K n den num (P i - left_coordinate_data p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    flag_vanishing_condition p K n den num (sum_coordinate_data p K n den * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def homogeneous_relation_power_transfer : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → sum_coordinate_data p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  witt_homogeneous_certificate p K n den num e u τ γ κ k → weighted_witt_fraction_bound p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure ArithmeticCoordinateBounds {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : number_field_log_bound F ≤ ρ * J
  small : ∀ g, lie_hom_of_commutator (c g) ≤ ρ * J
  size : ∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k
  det_den_ne_zero : eval_nested_mv_polynomial c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_nested_mv_polynomial c (z ∘ .inl) den * z (.inr l) = eval_nested_mv_polynomial c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ derivation_finset_prod M ≤ k * J

def TwistedHolomorphicRepresentation {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, lie_hom_of_commutator (H.coeff a) ≤ r) ∧ eval y H = 0

def ModelLiftingPrinciples : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def arithmetic_coordinate_condition_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    ArithmeticCoordinateBounds den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ derivation_finset_prod (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      witt_homogeneous_certificate p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def fueter_polya_parameter_condition : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    number_field_log_bound F ≤ ρ * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => exists_universal_support_polynomial p (fun _ : ι × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def faltings_coset_bound_2 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (AnalyticCoordinateData K n ι)) (g : AnalyticCoordinateData K n ι) (h ℓ t w v : Fin d → AnalyticCoordinateData K n ι), g ∈ weight_filtration_1 p _ K 1 c →
  (∀ i, h i ∈ weight_filtration_1 p _ K 1 c ∧ ℓ i ∈ weight_filtration_1 p _ K 1 c ∧ t i ∈ weight_filtration_1 p _ K 1 c ∧ w i ∈ weight_filtration_1 p _ K 1 c ∧ v i ∈ weight_filtration_1 p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → AnalyticCoordinateData K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weight_filtration_1 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * weight_filtration_1 p _ K 1 k

def arithmetic_polynomial_data_1 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, lie_hom_of_commutator (y i) ≤ Y) → L + Y + C * number_field_log_bound F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * number_field_log_bound F ∧
      lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ lie_hom_of_commutator (v b i) ≤ 2 * Real.log w

def nested_polynomial_evaluation_bounds : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, lie_hom_of_commutator (c g) ≤ L) →
    (∀ a, lie_hom_of_commutator ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, lie_hom_of_commutator (x l) ≤ L) → lie_hom_of_commutator (eval_nested_mv_polynomial c x f) ≤ N * L

def witt_variable_renaming_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * number_field_log_bound F

def number_field_polynomial_condition_49 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ lie_hom_of_commutator y ≤ derivation_finset_prod m + C * number_field_log_bound F

def bounded_common_denominator : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ lie_hom_of_commutator (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def integer_log_size_infinite_place_laws : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ number_field_log_bound F ∧ ∀ x y : 𝓞 F,
  lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y ∧ lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 ∧ lie_hom_of_commutator (-x) = lie_hom_of_commutator x ∧ 0 ≤ lie_hom_of_commutator x ∧
  (y ≠ 0 → lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y) ∧ ht (x : F) ≤ lie_hom_of_commutator x ∧
  derivation_finset_prod (Algebra.norm ℤ x) ≤ finrank ℚ F * lie_hom_of_commutator x ∧
  (x ≠ 0 → derivation_finset_prod (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n

def exists_small_nonzero_ideal_element_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (number_field_log_bound F) * t w

abbrev parameter_index_type (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def auxiliary_relation_polynomial {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (parameter_index_type α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def number_field_polynomial_condition_177 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, weighted_witt_fraction_bound p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : WittCoordinateLift p (parameter_index_type α β μ × Fin d) K,
      (∀ Q ∈ null (ι := parameter_index_type α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) K (l, q.2))
          (auxiliary_relation_polynomial (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, disjoint_average_norm_dist_bounds p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def arithmetic_coordinate_condition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), number_field_log_bound F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lie_hom_of_commutator U ≤ N * J ∧ M ≠ 0 ∧
      lie_hom_of_commutator M ≤ N * number_field_log_bound F ∧ lie_hom_of_commutator μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + place_selection_height β a b ≤ derivation_finset_prod (Algebra.norm ℤ U) + N * number_field_log_bound F

abbrev IndependentTriple (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev pol_104 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def IndependentTriple.exists_denominator_of_polynomial_relation {ι φ : Type} (f : φ) (s : Bool) : IndependentTriple ι φ := .inr (.inl (f, if s then 1 else 0))
def IndependentTriple.exists_torsion_scalar_translate {σ ν φ : Type} (o : Option σ) : IndependentTriple (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def triple_coordinate_term {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : IndependentTriple ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (IndependentTriple.exists_denominator_of_polynomial_relation f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def CompatiblePolynomialPresentation {γ ι ζ φ : Type} [Fintype φ] (𝒜 : SeparatingFormFamily γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (num : pol_104 ζ φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R),
    (IsUnit (eval_nested_mv_polynomial c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → eval_polynomial_mv_polynomial c t Θ 𝒜.W = 0 →
      let D := eval_nested_mv_polynomial c t 𝒜.D
      let β := fun f => eval_polynomial_mv_polynomial c t Θ (𝒜.β f)
      (IsUnit (eval_nested_mv_polynomial c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (IndependentTriple.exists_denominator_of_polynomial_relation f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (triple_coordinate_term A x D β 2 true)) ∧
      eval_nested_mv_polynomial c' x den * x (.inl none) ^ e * ∏ f, β f =
        eval_nested_mv_polynomial c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * triple_coordinate_term A x D β 2 true ∧
      (IsUnit (eval_nested_mv_polynomial c' x den) → ∀ w : pol_104 ζ φ → R, (∀ l, eval_nested_mv_polynomial c' x den * w l = eval_nested_mv_polynomial c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (IndependentTriple.exists_denominator_of_polynomial_relation f s) * eval_polynomial_mv_polynomial c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * triple_coordinate_term A x D β 2 true =
          x (.inr (.inr 0)) * (triple_coordinate_term A x D β 3 false + w none * triple_coordinate_term A x D β 2 true))

def compatible_presentation_of_degree_one : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : SeparatingFormFamily γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, CompatiblePolynomialPresentation 𝒜 A e den cof num

def witt_discriminant_condition : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → CompatiblePolynomialPresentation 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (c : γ → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n σ) (R : Fin m → φ → AnalyticCoordinateData (PrimeLocalAnalysis.padic_matrix_set_transform p) n ζ)
      (h : MvPolynomial σ (PrimeLocalAnalysis.padic_matrix_set_transform p)), h ≠ 0 → h.totalDegree ≤ e → disjoint_average_norm_dist_bounds p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_filtration_1 p _ _ 1 k ∧ 𝒜.CommonFormallyEtaleHypersurfaceChart p n c f (Q i) (R i f)) →
    ∀ (τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', witt_homogeneous_certificate p _ n (specialize c' den) (fun l => specialize c' (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def fueter_polya_parameters_of_place_bound : Prop := integer_log_size_infinite_place_laws → field_valued_point_place_bound_condition → fueter_polya_parameter_condition
def arithmetic_polynomial_system_1 : Prop := GrowthDualityHypotheses → faltings_coset_bound_2 → number_field_polynomial_condition_177
def arithmetic_polynomial_presentation : Prop :=
  integer_log_size_infinite_place_laws → fueter_polya_parameter_condition → number_field_polynomial_condition_177 → arithmetic_polynomial_data_1 → nested_polynomial_evaluation_bounds → witt_variable_renaming_condition → ModelLiftingPrinciples
def arithmetic_polynomial_of_growth_duality : Prop := GrowthDualityHypotheses → homogeneous_relation_power_transfer
def arithmetic_coordinates_of_model_lifting : Prop := integer_log_size_infinite_place_laws → homogeneous_relation_power_transfer → nested_polynomial_evaluation_bounds → ModelLiftingPrinciples → arithmetic_coordinate_condition_2
def arithmetic_coordinates_of_witt_renaming : Prop := integer_log_size_infinite_place_laws → witt_variable_renaming_condition → number_field_polynomial_condition_49 → bounded_common_denominator → arithmetic_coordinate_condition
def arithmetic_vanishing_condition : Prop := GrowthDualityHypotheses → nested_polynomial_evaluation_bounds → witt_discriminant_condition
def number_field_poly_system_condition : Prop := integer_log_size_infinite_place_laws → arithmetic_coordinate_condition_2 → arithmetic_coordinate_condition → compatible_presentation_of_degree_one → witt_discriminant_condition → bounded_common_denominator →
  nested_polynomial_evaluation_bounds → nat_predicate_condition (· = 1)
def number_field_polynomial_bounds : Prop := integer_log_size_infinite_place_laws → (exists_small_nonzero_ideal_element_3 → witt_variable_renaming_condition) ∧ nested_polynomial_evaluation_bounds ∧ bounded_common_denominator
def polynomial_data_of_determinant_condition : Prop := integer_log_size_infinite_place_laws → exists_symplectic_action_with_shift.Core.matrix_determinant_condition → number_field_polynomial_condition_49 ∧ arithmetic_polynomial_data_1

theorem model_criterion_of_size_and_lifting (growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses) (main : arithmetic_polynomial_of_growth_duality) (lattice : exists_symplectic_action_with_shift.Core.matrix_determinant_condition) (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws)
    (h_arg_3321 : exists_small_nonzero_ideal_element_3) (integers : number_field_polynomial_bounds) (integer_ring_data : polynomial_data_of_determinant_condition) (wide : fueter_polya_parameters_of_place_bound)
    (exists_supported_symplectic_reduction : faltings_coset_bound_2) (algebra : arithmetic_polynomial_system_1) (model_lifting_principles_1 : arithmetic_polynomial_presentation) (bounded_representation_of_valuation_tests : arithmetic_coordinates_of_model_lifting) (merge : arithmetic_coordinates_of_witt_renaming)
    (presentation_relation : compatible_presentation_of_degree_one) (input : arithmetic_vanishing_condition) (holomorphic_family_compact_estimate : number_field_poly_system_condition) : intermediate_field_integrality_condition_1 := fun curve_equation_bounds =>
  let ⟨witt_variable_renaming_of_polynomial_bounds, bound, denominator⟩ := integers exists_bihomogeneous_coordinates
  let ⟨residue, short⟩ := integer_ring_data exists_bihomogeneous_coordinates lattice
  holomorphic_family_compact_estimate exists_bihomogeneous_coordinates (bounded_representation_of_valuation_tests exists_bihomogeneous_coordinates (main growth_duality_hypotheses_of_size_bounds) bound
      (model_lifting_principles_1 exists_bihomogeneous_coordinates (wide exists_bihomogeneous_coordinates curve_equation_bounds) (algebra growth_duality_hypotheses_of_size_bounds exists_supported_symplectic_reduction) short bound (witt_variable_renaming_of_polynomial_bounds h_arg_3321)))
    (merge exists_bihomogeneous_coordinates (witt_variable_renaming_of_polynomial_bounds h_arg_3321) residue denominator) presentation_relation (input growth_duality_hypotheses_of_size_bounds bound) denominator bound

end w_arith.V.is_adapted_family
