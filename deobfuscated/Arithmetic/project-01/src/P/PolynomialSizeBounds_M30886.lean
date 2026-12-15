import P.EtaleSolution_M27190

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open AbcStatement_1 (ht)
open Fintype (card)

def witt_coordinate_span_1 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : WittCoordinateLift p κ S) : Submodule K S :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def filtered_submodule_condition {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure Int_103 (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace Int_103
variable {γ ι ζ φ μ κ : Type} (𝒜 : Int_103 γ ι ζ φ μ κ)
def Pol_100 (g : ℕ) : Prop :=
  Bounded_1 g 𝒜.D ∧ (∀ j f i, Bounded_1 g (𝒜.z j f i)) ∧ (∀ j f, Bounded_1 g (𝒜.β j f)) ∧ ∀ i, Bounded_1 g (𝒜.ρ i)
def exists_ring_model_of_galois_rat_func (j : μ) : SeparatingFormFamily γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def witt_generator_condition (p : ℕ) [Fact p.Prime] (n k len : ℕ) (pro_100 : ℕ → μ) (c : γ → witt_vector_ring p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S) (E : WittVector p S),
    let val := eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) x
    val 𝒜.D * E = 1 → filtered_submodule_condition (witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o : Option ι => o.elim E x) k)
      (witt_coordinate_span_1 p (padic_matrix_set_transform p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (padic_matrix_set_transform p) {(E * val (𝒜.β (pro_100 a) f)).coeff 0 ^ p ^ (n - 1)} *
        witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun i => E * val (𝒜.z (pro_100 a) f i)) k) len
end Int_103

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p))
  (ρ : κ → MvPolynomial α (witt_vector_ring p))
def admissible_sequence_family (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (α ⊕ β) S) (E : WittVector p S),
    witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) (num l)) →
    let 𝒪 := witt_evaluation_submodule p (padic_matrix_set_transform p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := witt_coordinate_span_1 p (padic_matrix_set_transform p) n k fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (padic_matrix_set_transform p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : AnalyticCoordinateData (padic_matrix_set_transform p) n (α ⊕ β), P ∈ weight_filtration_1 p _ _ τ (γ a) ∧ P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧
        q ∈ Submodule.span (padic_matrix_set_transform p) {ev (padic_matrix_set_transform p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (padic_matrix_set_transform p) _ x (P - left_coordinate_data p (padic_matrix_set_transform p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def graph_equations {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def polynomial_coefficient_bound_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : WittCoordinateLift p (α ⊕ β) S)
  (A : AnalyticCoordinateData K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_vector_mv_polynomial_eval p K (x ∘ .inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    flag_vanishing_condition p K n den num A

def witt_denominator_constant_coeff_eq_zero : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p)) (ρ : κ → MvPolynomial α (witt_vector_ring p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → admissible_sequence_family p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → witt_vector_ring p, (∀ i, eval x (graph_equations den num ρ i) = 0) →
      witt_polynomial_weight_condition p n (3 * len) k' x (graph_equations den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def failure_of_uniform_witt_admissibility : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → Bounded_1 g den → (∀ l, Bounded_1 g (num l)) →
  (∀ i, Bounded_1 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, eval_nested_mv_polynomial c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ log_residue_norm (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), g < p → IsUnit (s M) →
      admissible_sequence_family p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def exists_realization_with_prescribed_basis {γ ι φ μ : Type} (j : μ) : Option γ ⊕ IndependentTriple ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def weighted_specialization_condition : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : Int_103 γ ι ζ φ μ κ) (n k len g : ℕ) (pro_100 : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, CompatiblePolynomialPresentation (𝒜.exists_ring_model_of_galois_rat_func j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.Pol_100 g →
  (∀ j, Bounded_1 g (den j) ∧ Bounded_1 g (cof j) ∧ ∀ l, Bounded_1 g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, eval_nested_mv_polynomial c' x (ρ' i) = (c' none * x (.inl none)) ^ g * eval_nested_mv_polynomial c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_ring p) (c : γ → witt_vector_ring p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.witt_generator_condition p n k len pro_100 c → ∀ (τ : _ ⊕ μ × pol_104 ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    admissible_sequence_family p n (specialize c' (∏ j, rename (exists_realization_with_prescribed_basis j) (den j)))
      (fun l => specialize c' (rename (exists_realization_with_prescribed_basis l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (exists_realization_with_prescribed_basis j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (pro_100 a, .inr 0)) τ
      (fun a => τ (.inl (.inr (pro_100 a, .inr 1))) + s' (pro_100 a) + (n * k : ℕ) * s (pro_100 a)) k' len

def not_forall_place_selection_height_ge : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : Int_103 γ ι ζ φ μ κ) (n len y g : ℕ) (pro_100 : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.Pol_100 g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.witt_generator_condition p n g len pro_100 c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (RelativeForm_1.height_1 c + number_field_bound (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → (∀ j f, eval_nested_mv_polynomial c t (𝒜.β j f) ≠ 0) → (∀ i, eval_nested_mv_polynomial c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (eval_nested_mv_polynomial c t (𝒜.z j (a j w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (eval_nested_mv_polynomial c t (𝒜.z j (b j w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      place_selection_height (fun f => eval_nested_mv_polynomial c t (𝒜.β (pro_100 i) f) / eval_nested_mv_polynomial c t 𝒜.D) (a (pro_100 i)) (b (pro_100 i))

def witt_complexity_transfer : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_coefficient_bound_8
def arithmetic_polynomial_system : Prop := GrowthDualityHypotheses → SeparatingFormFamily.polynomial_elimination_condition_70 → polynomial_coefficient_bound_8 → witt_denominator_constant_coeff_eq_zero
def symplectic_polynomial_condition : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → RelativeForm_1.number_field_polynomial_threshold_bound (hom_congruence_of_trace_nondegenerate 0 1) →
  RelativeForm_1.exists_weighted_witt_specialization fun y => (y + 2) ^ (6 * 10 ^ 18)
def arithmetic_generator_condition : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → model_lifting_polynomial_condition → EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 (hom_congruence_of_trace_nondegenerate 0 1) →
  (RelativeForm_1.exists_weighted_witt_specialization fun y => (y + 2) ^ (6 * 10 ^ 18)) → witt_denominator_constant_coeff_eq_zero → failure_of_uniform_witt_admissibility fun y => (y + 2) ^ (2 * 10 ^ 19)
def polynomial_size_arithmetic_bound : Prop := SeparatingFormFamily.polynomial_elimination_condition_70 → local_taylor_congruence.mv_polynomial_degree_condition_3 → weighted_specialization_condition fun g => (g + 2) ^ 20
def arithmetic_relation_condition_2 : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → logarithmic_height_finite_place_condition → EffectiveForm_1.bombieri_lang_height_conjecture_1 →
  ExplicitInequalities_1.place_selection_height_inequality (hom_congruence_of_trace_nondegenerate 0 1) → EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_88 (hom_congruence_of_trace_nondegenerate 0 1) → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) →
  (weighted_specialization_condition fun g => (g + 2) ^ 20) → (failure_of_uniform_witt_admissibility fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  not_forall_place_selection_height_ge fun y => (y + 2) ^ 10 ^ 20

end w_arith.FixedDegree_1
