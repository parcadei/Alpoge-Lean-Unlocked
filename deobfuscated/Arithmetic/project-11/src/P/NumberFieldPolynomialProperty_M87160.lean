import P.PrimeFamilyCompatibility_M09895

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open scoped NNReal BigOperators
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def filtration_comparison_of_congruence : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ ≤
    weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y') (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T') θ

def number_field_polynomial_property : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], w_arith.ConstantTuple_1.fueter_polya_parameter_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Pol_101 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          weight_filtration_1 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w_arith.ConstantTuple_1.fueter_polya_parameter_bound d n M) →
        Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval z (Ξ l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def integer_array_compatible (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def relation_filtration_submodule (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) (j : ℕ) :
        Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :=
  weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ w_arith.associated_submodule_2 p _ n k r ⊔ w_arith.null p _ n k r τ γ U j) * weight_filtration_1 p
        _ _ 1 k

end

def monomial_count_condition : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → w_arith.has_negligible_height k Q J F →
  w_arith.derivation_finset_prod (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def finite_ball_condition_1 (y : FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℤ)
    (w : BoundedLatticePairs (w_arith.SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k))))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ uniform_projective_property p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
      (⟨Q, h⟩ : uniform_projective_property p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p _ N y w

variable (n) in
def lift_relation_term (i : Fin s) (v : RelationTerm (fun _ : ι => n)) : RelationTerm (finite_ball_iteration_bound ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def coordinate_polynomial_atlas (i : Fin s) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (finite_ball_iteration_bound ι κ φ n s) :=
  rename (lift_relation_term (κ := κ) (φ := φ) n i)

def filtered_polynomial_atlas : WittCoordinateLift p (PrimeFamilyCompatibility ι κ φ s) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) :=
    exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)

def indexed_witt_lift_2 (i : Fin s) : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) :=
  fun l => filtered_polynomial_atlas (κ := κ) (φ := φ) (n := n) p (.inl l) -
      filtered_polynomial_atlas (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def padic_atlas_monomial_condition : Prop := filtration_comparison_of_congruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        integer_array_compatible p n y' (pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mat_100 (fun _ : κ => n)) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s))
        (ana_102 : ℝ),
      3 * real_place_factor_1 k s * N < finrank_adjoin_le_card_of_galois_labels p 1 B → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * finrank_adjoin_le_card_of_galois_labels p 1 B + ana_102 < N →
      finite_ball_condition_1 p N y' (coordinate_lattice_pairs κ n i ⊓ bounded_parameter_pairs κ n)
          (padic_atlas_map (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n)
            (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c))
          (monomial B 1)) * A)

def coordinate_lattice_finite_ball_condition : Prop := filtration_comparison_of_congruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        integer_array_compatible p n y' (pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) (ana_102 : ℝ),
      0 ≤ gg → (gg + 3 * real_place_factor_1 k s) * N < E → A ∈ weight_filtration_1 p _ _ 1 ana_102 → k * (E : ℝ) + ana_102 < N →
      finite_ball_condition_1 p N y' (coordinate_lattice_pairs κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + real_place_factor_1 k s)))
        (padic_atlas_map (κ := κ) (φ := φ) (s := s) p n
            (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def polynomial_lift_condition_3 : Prop := filtration_comparison_of_congruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : FieldPointFunctor ι s (finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℤ),
        integer_array_compatible p n y' (pointed_extension_substitution (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n))
        (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) (bounded_automorphy_condition ana_102 : ℝ),
      0 < (i : ℕ) → C ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition → A ∈ weight_filtration_1 p _ _ 1 ana_102 → bounded_automorphy_condition + ana_102 < N →
      ∃ S : Finset (Mat_100 (fun _ : ι => n)), (∀ J ∈ S, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * real_place_factor_1 k s * N ∧
          coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition ∧
          ∀ i' : Fin s, i' < i → coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i')) (2 * real_place_factor_1 k s * N)) ∧
        finite_ball_condition_1 p N y' (coordinate_lattice_pairs κ n i) (padic_atlas_map (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def polynomial_weight_condition : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, padic_atlas_map (κ := κ) (φ := φ) (s := s) p n
      (disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weight_filtration_1 p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) ∧
  ∀ B : Mat_100 (fun _ : κ => n), padic_atlas_map (κ := κ) (φ := φ) (s := s) p n
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n)
          (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) (monomial B 1)) ∈
    weight_filtration_1 p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B)

end ExplicitBounds_1.ArithmeticGrowth
