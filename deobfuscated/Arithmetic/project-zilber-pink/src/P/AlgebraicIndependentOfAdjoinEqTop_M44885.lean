module

public import P.HalfSupportIntegralEqRange_M85615

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections

open Classical in
def algebraic_independent_of_adjoin_eq_top (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem indicator_eq_one_of_true (h : p) : algebraic_independent_of_adjoin_eq_top p = 1 := if_pos h
theorem indicator_eq_zero_of_not (h : ¬p) : algebraic_independent_of_adjoin_eq_top p = 0 := if_neg h
@[simp] theorem indicator_true : algebraic_independent_of_adjoin_eq_top True = 1 := indicator_eq_one_of_true trivial
@[simp] theorem false_indicator_eq_zero : algebraic_independent_of_adjoin_eq_top False = 0 := indicator_eq_zero_of_not not_false
theorem indicator_congr (h : p ↔ q) : algebraic_independent_of_adjoin_eq_top p = algebraic_independent_of_adjoin_eq_top q := congrArg algebraic_independent_of_adjoin_eq_top (propext h)
theorem indicator_eq_ite [Decidable p] : algebraic_independent_of_adjoin_eq_top p = if p then 1 else 0 := by
  by_cases h : p <;> simp [algebraic_independent_of_adjoin_eq_top, h]
theorem residual_independence_nonzero_consequence (h : algebraic_independent_of_adjoin_eq_top p ≠ 0) : p := Classical.byContradiction fun hp => h (indicator_eq_zero_of_not hp)

theorem indicator_and_1 : algebraic_independent_of_adjoin_eq_top (p ∧ q) = algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [algebraic_independent_of_adjoin_eq_top, hp, hq]

theorem prod_indicator_eq_indicator_forall {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, algebraic_independent_of_adjoin_eq_top (r i) = algebraic_independent_of_adjoin_eq_top (∀ i, r i) := by
  by_cases h : ∀ i, r i <;> simp [algebraic_independent_of_adjoin_eq_top, prod_ite_zero, h]

theorem sum_delta_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, algebraic_independent_of_adjoin_eq_top (i = a) * g i = g a := by
  classical
  simp [algebraic_independent_of_adjoin_eq_top]

theorem sum_indicator_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, algebraic_independent_of_adjoin_eq_top (a = i) * g i = g a := by
  classical
  simp [algebraic_independent_of_adjoin_eq_top]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

def power_series_lift_of_generators (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.pol_100 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, algebraic_independent_of_adjoin_eq_top (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  rw [h k hk y']; simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [sum_delta_mul]

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.pol_100 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk y']

theorem Loc.loc_of_precomp (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk y', one_mul]

theorem Loc.bound_index {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = algebraic_independent_of_adjoin_eq_top (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.pol_100 G (fun _ => σ) fun k hk y' => by
    rw [hf' k hk, ← sum_delta_mul (φ k) (G y')]
    exact sum_congr rfl fun i _ => by rw [hf k hk, mul_comm]

theorem Loc.loc_of_indicator_factor {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = algebraic_independent_of_adjoin_eq_top (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  letI s : Setoid Y := ⟨R, hR⟩
  refine ⟨fun y' y => G y y' * algebraic_independent_of_adjoin_eq_top (y = (⟦y⟧ : Quotient s).out), fun k hk y' => ?_⟩
  have hc : ∀ y, y = (⟦y⟧ : Quotient s).out ∧ R y (φ k) ↔ y = (⟦φ k⟧ : Quotient s).out :=
    fun y => ⟨fun h => h.1.trans (congrArg Quotient.out (Quotient.sound h.2)), by
      rintro rfl; exact ⟨by rw [Quotient.out_eq], Quotient.mk_out (s := s) _⟩⟩
  simp only [hf k hk, hf' k hk, mul_assoc, ← indicator_and_1, fun y => indicator_congr (hc y)]
  exact (congrFun (hG _ _ (Quotient.mk_out (φ k))) y').symm.trans
    ((sum_delta_mul _ fun y => G y y').symm.trans (sum_congr rfl fun y _ => mul_comm _ _))

end loc

theorem based_comparison_reindex [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    BasedComparisonFamily (power_series_lift_of_generators c' f') (power_series_lift_of_generators c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [map_sum_bilinear_columns, power_series_lift_of_generators, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem product_block_expansion (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    exists_bounded_integer_kernel_generators (power_series_lift_of_generators c f) (power_series_lift_of_generators c' f') =
      power_series_lift_of_generators (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [exists_bounded_integer_kernel_generators, power_series_lift_of_generators, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem power_series_lift_product {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    family_comparison_of_pointwise (fun i => power_series_lift_of_generators (fun _ => 1) (f i)) =
      power_series_lift_of_generators (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [family_comparison_of_pointwise, power_series_lift_of_generators, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem family_value_eq_image_lift (F : Flat) (y : P → double_block_equiv) (S : Finset P) :
    F.g (fun v : S => y v) = witt_lift_binary_variable_weight (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (bounded_set_functional_nonneg Bornology.isBounded_empty)
        ((bounded_set_bound_mono (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (singleton_content_eq_zero 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.eval_eq_half_support_integral, half_support_integral_eq_range]
    congr 1; ext; simp

def int_100 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  power_series_lift_of_generators (fun _ : A => 1) fun p l x => algebraic_independent_of_adjoin_eq_top (p ∈ S → x = l)

omit [DecidableEq P] in
theorem weighted_product_prime_estimate {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ int_100 A S = c • finite_product_integrality S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, Nat.cast_ne_zero.2 Fintype.card_ne_zero, funext fun x => ?_⟩
    simp [int_100, power_series_lift_of_generators, finite_product_integrality]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [int_100, power_series_lift_of_generators, one_mul, prod_indicator_eq_indicator_forall, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => indicator_eq_zero_of_not fun h => hl (h u hu).symm]
    exact (indicator_congr ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans indicator_eq_ite

theorem integral_residue_pair_ne_zero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : int_100 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := weighted_product_prime_estimate (A := A) S
  rw [h]; exact smul_ne_zero hc (finite_assignment_bound _)

theorem residue_value_eq_image_weight_mul_log (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → double_block_equiv) :
    F.val (is_term_eval_section (int_100 A S) y) = witt_lift_binary_variable_weight (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := weighted_product_prime_estimate (A := A) S
  rw [h, F.smul hc, F.eval_section_val, family_value_eq_image_lift]

omit [Fintype P] [DecidableEq P] in
def agree_on_incident_indices {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem incident_agreement_equivalence {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (agree_on_incident_indices (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem equivalence_prod {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section operator_family_lipschitz_bound
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def operator_family_lipschitz_bound : (P → ∀ n, L n) → ℚ := power_series_lift_of_generators (fun _ : ∀ n, L n => 1) fun p l x => algebraic_independent_of_adjoin_eq_top (agree_on_incident_indices S p x l)

omit [DecidableEq P] in
theorem operator_lipschitz_eq_comparison : operator_family_lipschitz_bound L S = family_comparison_of_pointwise (X := fun n (_ : P) => L n) fun n => int_100 (L n) (S n) := by
  refine Eq.trans ?_ (power_series_lift_product fun n p (l x : L n) => algebraic_independent_of_adjoin_eq_top (p ∈ S n → x = l)).symm
  simp only [operator_family_lipschitz_bound, agree_on_incident_indices, prod_indicator_eq_indicator_forall]

variable [∀ n, Nonempty (L n)]

theorem operator_lipschitz_bound_ne_zero : operator_family_lipschitz_bound L S ≠ 0 := by
  rw [operator_lipschitz_eq_comparison]; exact product_form_ne_zero fun n => integral_residue_pair_ne_zero (S n)

theorem flat_eval_formula (F : Flat) (y : P → double_block_equiv) :
    F.val (is_term_eval_section (operator_family_lipschitz_bound L S) y) = ∑ n, witt_lift_binary_variable_weight (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [operator_lipschitz_eq_comparison, F.family_comparison_of_pointwise]
  · exact sum_congr rfl fun n _ => residue_value_eq_image_weight_mul_log F (S n) y
  · exact fun n => integral_residue_pair_ne_zero (S n)

end operator_family_lipschitz_bound

end Ari_102.FiniteConfigurations.FiniteSelections
