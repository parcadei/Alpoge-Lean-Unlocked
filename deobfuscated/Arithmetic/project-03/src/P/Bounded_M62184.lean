module
public import P.PrimeFieldCondition_M93139
public import P.EtaleSolutionCombinedBound_M98778

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField IsDedekindDomain Filter
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition

def Bounded_1 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def height_polynomial_bound (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded_1 g (q.coeff k)
def parametric_polynomial_condition_1 (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ ι η ζ φ) : Prop :=
  Bounded_1 g 𝒜.D ∧ height_polynomial_bound g 𝒜.W ∧ (∀ f, height_polynomial_bound g (𝒜.be f)) ∧ (∀ f i, height_polynomial_bound g (𝒜.y f i)) ∧
    (∀ f i, height_polynomial_bound g (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) ∧ (∀ f i, height_polynomial_bound g (𝒜.prime_ideal_matrix_lift f i)) ∧ ∀ f i, height_polynomial_bound g (𝒜.adjoint_conjugate_bracket_coordinates f i)
def projective_coset_condition (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) : Prop :=
  Bounded_1 g 𝓜.dl ∧ height_polynomial_bound g 𝓜.W ∧ (∀ f, height_polynomial_bound g (𝓜.el f)) ∧ (∀ f, height_polynomial_bound g (𝓜.mp f)) ∧
    ∀ β, Bounded_1 g (𝓜.P β)

theorem eventually_bounded_polynomial {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded_1 g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem eventually_polynomial_height_bound {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, height_polynomial_bound g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => eventually_bounded_polynomial (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem eventually_dedekind_condition {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : NaturalScalarFamilyCondition γ ι η ζ φ) :
    ∀ᶠ g in atTop, parametric_polynomial_condition_1 g 𝒜 :=
  (eventually_bounded_polynomial _).and <| (eventually_polynomial_height_bound _).and <|
    (eventually_all.2 fun _ => eventually_polynomial_height_bound _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_polynomial_height_bound _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_polynomial_height_bound _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_polynomial_height_bound _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_polynomial_height_bound _)

theorem eventually_projective_coset_condition {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) :
    ∀ᶠ g in atTop, projective_coset_condition g 𝓜 :=
  (eventually_bounded_polynomial _).and <| (eventually_polynomial_height_bound _).and <|
    (eventually_all.2 fun _ => eventually_polynomial_height_bound _).and <|
    (eventually_all.2 fun _ => eventually_polynomial_height_bound _).and (eventually_all.2 fun _ => eventually_bounded_polynomial _)

def exists_filtered_coordinate_subspace (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : AnalyticCoordinateData K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    sum_coordinate_data p K n (β := β) den ≠ 0 → FilteredLocalRepresentation p K n den num e u k P → ∃ 𝒳, FilteredCoordinateSubspace p K n den num e u a t κ E k' P 𝒳
def finite_height_parameters (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → has_negligible_height k Q J den → (∀ l, has_negligible_height k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, derivation_finset_prod (z (.inl (u f))) / J → M ≠ 0 → derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) τ γ,
        FilteredLocalRepresentation p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ has_negligible_height κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def parametric_height_bounds {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ n C infinite_place_bounds_1 k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * derivation_finset_prod (c g) ≤ J) → 𝒜.PolynomialTraceRealization c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → normalized_residue_map c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (normalized_residue_map c t)).Separable) →
      M ≠ 0 → derivation_finset_prod M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → IntegralFieldRealization L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L))).Splits →
        (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L))).Splits) → residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.bilinear_map_mem_of_compatible c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.integer_constraint_entry c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.mixed_monomial_coordinate c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.ideal_multiplicity_le (cls q) = false → δ < (q : ℕ) ∧ ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝒜.definable_exists_coordinates c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.integer_constraint_entry c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.mixed_monomial_coordinate c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (exists_invariant_of_bounded_degree (w q) q (𝒜.bilinear_map_mem_of_compatible c t ϑ (cls q)) - 1 - if 𝒜.ideal_multiplicity_le (cls q) then (C * (infinite_place_bounds_1 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧
              R f ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) infinite_place_bounds_1 ∧ 𝒜.CommonFormallyEtaleHypersurfaceChart c p n f Q₀ (R f)) →
        Bou_100 κ m J fun l => t (.inl l)
def projective_image_height_bounds {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * derivation_finset_prod (c g) ≤ J) → 𝓜.PolynomialTraceRealization c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → normalized_residue_map c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (normalized_residue_map c t)).Separable) →
      E ≠ 0 → Q * derivation_finset_prod E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → IntegralFieldRealization L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (normalized_residue_map c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (normalized_residue_map c fun i => (t i : L))).Splits) → residue_weighted_subobject c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (exists_invariant_of_bounded_degree (w q) q (𝓜.val c t ϑ (𝓜.normalized_coordinate_ratio (β q))) - 𝓜.exi_112 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.normalized_coordinate_ratio βi))‖ →
        Bou_100 κ m J t

def integral_lift_comparison_condition (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    finite_height_parameters α β σ φ n k (exists_integral_lift_of_integer g) m (intertwining_operator_comparison g m) (intertwining_operator_comparison g m)
def height_growth_condition_for_functions (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    arithmetic_parameter_condition_2 σ ν ζ φ n k (exists_integral_lift_of_integer g) m (intertwining_operator_comparison g m) (intertwining_operator_comparison g m)
def iterated_height_growth_condition (local_log_height : ℕ → ℕ → ℕ) (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (infinite_place_bounds_1 k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.prime_ideal_matrix_lift f i).natDegree ≤ δ) →
    δ + n + infinite_place_bounds_1 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → parametric_polynomial_condition_1 g 𝒜 → parametric_height_bounds 𝒜 δ n (local_log_height δ n) infinite_place_bounds_1 k (exists_integral_lift_of_integer g) m (intertwining_operator_comparison g m) (intertwining_operator_comparison g m)
def effective_height_condition_1 (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → projective_coset_condition g 𝓜 →
    projective_image_height_bounds 𝓜 k (exists_integral_lift_of_integer g) m (intertwining_operator_comparison g m) (intertwining_operator_comparison g m)

theorem exists_bombieri_parameters : polynomial_moment_hypothesis ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, exists_filtered_coordinate_subspace s n k t a κ E k' :=
  Iff.rfl

variable {local_log_height : ℕ → ℕ → ℕ} {exists_integral_lift_of_integer : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ}

theorem integral_lift_comparison_condition.bounded_representation_of_valuation_tests (h : integral_lift_comparison_condition exists_integral_lift_of_integer intertwining_operator_comparison) : ideal_parameter_bound :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem height_growth_condition_for_functions.bounded_comparison_of_total_degree (h : height_growth_condition_for_functions exists_integral_lift_of_integer intertwining_operator_comparison) : indexed_substitution_condition :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem iterated_height_growth_condition.coordinate_field_condition_of_hypersurface (h : iterated_height_growth_condition local_log_height exists_integral_lift_of_integer intertwining_operator_comparison) : arithmetic_local_condition_2 := by
  intro δ n hn
  refine ⟨local_log_height δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinite_place_bounds_1 k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + infinite_place_bounds_1 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (eventually_dedekind_condition 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 infinite_place_bounds_1 k g m hn hk hW hm hg hb⟩⟩

theorem effective_height_condition_1.complex_differentiable_iff_antilinear_zero (h : effective_height_condition_1 exists_integral_lift_of_integer intertwining_operator_comparison) : arithmetic_dedekind_domain_condition := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (eventually_projective_coset_condition 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def comparison_size_bound (size : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (intertwining_operator_comparison (size g) m + 1) * size g
def height_bound_composition (exists_integral_lift_of_integer : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, polynomial_bound_condition B → integral_lift_comparison_condition exists_integral_lift_of_integer fun g m => (B (size g m) + 1) * size g m
def size_growth_condition (size : ℕ → ℕ) : Prop :=
  ∀ (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), integral_lift_comparison_condition exists_integral_lift_of_integer intertwining_operator_comparison → height_growth_condition_for_functions (exists_integral_lift_of_integer ∘ size) (comparison_size_bound size intertwining_operator_comparison)
def local_height_size_condition (local_log_height : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), height_growth_condition_for_functions exists_integral_lift_of_integer intertwining_operator_comparison → iterated_height_growth_condition local_log_height (exists_integral_lift_of_integer ∘ size) (comparison_size_bound size intertwining_operator_comparison)
def local_log_height_bound (local_log_height : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), iterated_height_growth_condition local_log_height exists_integral_lift_of_integer intertwining_operator_comparison → effective_height_condition_1 (exists_integral_lift_of_integer ∘ size) (comparison_size_bound size intertwining_operator_comparison)

theorem finite_size_composition_criterion {B : ℕ → ℕ} {h_arg_8152 : ℕ → ℕ → ℕ} {size₁ size₂ h_arg_14836 : ℕ → ℕ} (hB : polynomial_bound_condition B)
    (h₀ : height_bound_composition exists_integral_lift_of_integer h_arg_8152) (h₁ : size_growth_condition size₁) (h₂ : local_height_size_condition local_log_height size₂) (h₃ : local_log_height_bound local_log_height h_arg_14836) :
    effective_height_condition_1 (((exists_integral_lift_of_integer ∘ size₁) ∘ size₂) ∘ h_arg_14836) (comparison_size_bound h_arg_14836 (comparison_size_bound size₂ (comparison_size_bound size₁
      fun g m => (B (h_arg_8152 g m) + 1) * h_arg_8152 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
