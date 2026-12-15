import P.IndependentTriple_M69566

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
  w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def polynomial_local_condition : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ),
    Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ)
      (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, lie_hom_of_commutator (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 →
        TwistedHolomorphicRepresentation κ L y

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
  w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V (eval_nested_mv_polynomial)

def eval_specialize_eq_map_nested_eval : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (eval_nested_mv_polynomial c x g)

def witt_denominator_ne_zero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n →
      (eval x den).coeff 0 ≠ 0 →
    sum_coordinate_data p K n (β := β) den ≠ 0

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial NumberField Module w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V (eval_nested_mv_polynomial)

namespace ArithmeticPolynomials_11

variable {F : Type} [Field F] [NumberField F]

theorem commutator_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, NumberField.house]

theorem lie_hom_nat_cast (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (n : ℕ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := by
  simpa using ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem commutator_height_one (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  simpa [derivation_finset_prod] using lie_hom_nat_cast (F := F) exists_bihomogeneous_coordinates 1

theorem lie_hom_sum (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    lie_hom_of_commutator (∏ i ∈ s, g i) ≤ ∑ i ∈ s, lie_hom_of_commutator (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commutator_height_one exists_bihomogeneous_coordinates]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((exists_bihomogeneous_coordinates F).2 (g a) (∏ i ∈ s, g i)).1]

theorem height_pow_le_mul (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  simpa using lie_hom_sum exists_bihomogeneous_coordinates (Finset.range n) (fun _ => x)

theorem monomial_bound_of_degree (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, lie_hom_of_commutator (y j) ≤ B) : lie_hom_of_commutator (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (lie_hom_sum exists_bihomogeneous_coordinates _ _).trans (Finset.sum_le_sum fun j _ =>
    (height_pow_le_mul exists_bihomogeneous_coordinates _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem height_sum_le_add_card (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lie_hom_of_commutator (g i) ≤ B) : lie_hom_of_commutator (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commutator_map_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((exists_bihomogeneous_coordinates F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (lie_hom_of_commutator (g a)) (lie_hom_of_commutator (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem integral_matrix_estimate_1 (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {μ : Type} [Fintype μ] [DecidableEq μ]
    (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, lie_hom_of_commutator (A i j) ≤ B) :
    lie_hom_of_commutator A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_loc_5629 : ∀ π : Equiv.Perm μ, lie_hom_of_commutator (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤
      Fintype.card μ * B := by
    intro π
    have hp : lie_hom_of_commutator (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (lie_hom_sum exists_bihomogeneous_coordinates _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((exists_bihomogeneous_coordinates F).2 _ 0).2.2.1]
  refine (height_sum_le_add_card exists_bihomogeneous_coordinates _ _ (by positivity) fun π _ => h_loc_5629 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end ArithmeticPolynomials_11

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)

namespace polynomial_local_condition

theorem commutator_map_zero {F : Type} [Field F] [NumberField F] : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, NumberField.house]

theorem coeff_sum_monomial_of_injective {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_monic_17 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_monic_17.ne hi]
  · simp

theorem coeff_sum_monomials_zero {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end polynomial_local_condition

open polynomial_local_condition in
theorem polynomial_local_condition_holds : polynomial_local_condition := by
  intro σ μ _ κ mon h_monic_17 exists_weighted_homogeneous_monic_relation F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_monomial_of_injective mon h_monic_17 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (exists_weighted_homogeneous_monic_relation b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_monomial_of_injective mon h_monic_17 c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_monomials_zero mon c a ha, commutator_map_zero]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open MvPolynomial w_arith.V.is_adapted_family
open w_arith.V (eval_nested_mv_polynomial)

theorem polynomial_property_holds : eval_specialize_eq_map_nested_eval := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, eval_nested_mv_polynomial]
  | add p q hp hq => simp only [specialize, eval_nested_mv_polynomial, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, eval_nested_mv_polynomial, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

end

end

section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace witt_denominator_ne_zero

theorem witt_eval_coeff_zero_1 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem eval_witt_denominator (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [witt_vector_mv_polynomial_eval, coe_eval₂Hom, witt_eval_coeff_zero_1, ← AlgHom.coe_toRingHom, hom_eval₂,
      MvPolynomial.eval,
    coe_eval₂Hom, witt_eval_coeff_zero_1]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply,
        AlgHom.coe_toRingHom]
    exact aeval_X _ _

end witt_denominator_ne_zero

open witt_denominator_ne_zero in
theorem witt_denominator_nonzero : witt_denominator_ne_zero := by
  intro p _ K _ n α β den x hn hx h_loc_16210
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) h_loc_16210
  rw [sum_coordinate_data, map_pow, eval_witt_denominator p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

end

end
