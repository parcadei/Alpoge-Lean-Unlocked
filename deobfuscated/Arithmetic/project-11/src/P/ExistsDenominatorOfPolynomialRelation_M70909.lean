import P.TorusApproximationOfLinearMaps_M47533
import P.ParametricPolynomialData_M30371

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module _root_.AbcStatement_1
open ExplicitBounds_1.IntegralPolynomialModel (polynomial_coordinate_index vanishes_on_witt_graph torus_approximation_of_linear_maps sum_variable_polynomial left_variable
    right_witt_coordinate_lift)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def weighted_witt_fraction_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (polynomial_coordinate_index K n (α ⊕ β)), 𝒳 ≤ weight_filtration_1 p _ K 1 k ∧ 𝒳 ≤ weight_filtration_1 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 k,
      sum_variable_polynomial p K n den ^ E * (Q - left_variable p K n u ^ a * B) ∈
        w_arith.associated_submodule_2 p K n k (right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      sum_variable_polynomial p K n den ^ E * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ w_arith.associated_submodule_2 p K n k (right_witt_coordinate_lift p K n den num)) * weight_filtration_1 p _ K 1 k

def witt_polynomial_weight_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → polynomial_coordinate_index K n (α ⊕ β)) (A : Fin m → polynomial_coordinate_index K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ weight_filtration_1 p _ K τ γ ∧ P i ∈ weight_filtration_1 p _ K 1 k ∧ R i ∈ weight_filtration_1 p _ K 1 k ∧ A i ∈ weight_filtration_1 p _ K 1 k ∧
      vanishes_on_witt_graph p K n den num (P i - left_variable p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    vanishes_on_witt_graph p K n den num
      (sum_variable_polynomial p K n den * disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, torus_approximation_of_linear_maps p K n .inl (A i) * P i)

structure ArithmeticCoordinateBounds {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : w_arith.translated_modular_norm.number_field_log_bound F ≤ ρ * J
  small : ∀ g, w_arith.translated_modular_norm.lie_hom_of_commutator (c g) ≤ ρ * J
  size : ∀ l, w_arith.translated_modular_norm.lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k
  det_den_ne_zero : eval_sum_vars c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_sum_vars c (z ∘ .inl) den * z (.inr l) = eval_sum_vars c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ w_arith.derivation_finset_prod M ≤ k * J

def bounded_integral_coordinates_1 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, w_arith.translated_modular_norm.lie_hom_of_commutator (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev polynomial_relation_index (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def auxiliary_relation_polynomial {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (polynomial_relation_index α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev polynomial_index_family (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev polynomial_index_type_of_two_types (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def polynomial_index_family.exists_denominator_of_polynomial_relation {ι φ : Type} (f : φ) (s : Bool) : polynomial_index_family ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def polynomial_index_family.exists_torsion_scalar_translate {σ ν φ : Type} (o : Option σ) : polynomial_index_family (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def triple_coordinate_term {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : polynomial_index_family ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (polynomial_index_family.exists_denominator_of_polynomial_relation f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def CompatiblePolynomialPresentation {γ ι ζ φ : Type} [Fintype φ] (𝒜 : ParametricPolynomialData γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ)
    (num : polynomial_index_type_of_two_types ζ φ → MvPolynomial (Option γ ⊕ polynomial_index_family ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : polynomial_index_family ι φ → R),
    (IsUnit (eval_sum_vars c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → eval_parameter_polynomial c t Θ 𝒜.W = 0 →
      let D := eval_sum_vars c t 𝒜.D
      let β := fun f => eval_parameter_polynomial c t Θ (𝒜.β f)
      (IsUnit (eval_sum_vars c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (polynomial_index_family.exists_denominator_of_polynomial_relation f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (triple_coordinate_term A x D β 2 true)) ∧
      eval_sum_vars c' x den * x (.inl none) ^ e * ∏ f, β f =
        eval_sum_vars c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          triple_coordinate_term A x D β 2 true ∧
      (IsUnit (eval_sum_vars c' x den) → ∀ w : polynomial_index_type_of_two_types ζ φ → R,
        (∀ l, eval_sum_vars c' x den * w l = eval_sum_vars c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (polynomial_index_family.exists_denominator_of_polynomial_relation f s) * eval_parameter_polynomial c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * triple_coordinate_term A x D β 2 true =
            x (.inr (.inr 0)) *
              (triple_coordinate_term A x D β 3 false + w none * triple_coordinate_term A x D β 2 true))

def ideal_element_log_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F

def exists_common_denominator_with_height_bounds : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ w_arith.translated_modular_norm.lie_hom_of_commutator (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
