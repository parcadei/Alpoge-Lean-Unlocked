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

theorem indicator_eq_one_of_true (h : p) : algebraic_independent_of_adjoin_eq_top p = 1 := ite_eq_left h
theorem indicator_eq_zero_of_not (h : ¬p) : algebraic_independent_of_adjoin_eq_top p = 0 := ite_eq_right h
@[simp] theorem indicator_true : algebraic_independent_of_adjoin_eq_top True = 1 := indicator_eq_one_of_true trivial
@[simp] theorem false_indicator_eq_zero : algebraic_independent_of_adjoin_eq_top False = 0 := indicator_eq_zero_of_not id
theorem indicator_congr (h : p ↔ q) : algebraic_independent_of_adjoin_eq_top p = algebraic_independent_of_adjoin_eq_top q := by rw [propext h]
theorem indicator_eq_ite [Decidable p] : algebraic_independent_of_adjoin_eq_top p = if p then 1 else 0 := by
  split_ifs with h
  exacts [indicator_eq_one_of_true h, indicator_eq_zero_of_not h]
theorem residual_independence_nonzero_consequence (h : algebraic_independent_of_adjoin_eq_top p ≠ 0) : p := by_contra fun hp => h (indicator_eq_zero_of_not hp)

theorem indicator_and_1 : algebraic_independent_of_adjoin_eq_top (p ∧ q) = algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prod_indicator_eq_indicator_forall {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, algebraic_independent_of_adjoin_eq_top (r i) = algebraic_independent_of_adjoin_eq_top (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [indicator_eq_one_of_true h, prod_eq_one fun i _ => indicator_eq_one_of_true (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [indicator_eq_zero_of_not h, prod_eq_zero (mem_univ i) (indicator_eq_zero_of_not hi)]

theorem sum_delta_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, algebraic_independent_of_adjoin_eq_top (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [indicator_eq_zero_of_not hi, zero_mul], indicator_eq_one_of_true rfl, one_mul]

theorem sum_indicator_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, algebraic_independent_of_adjoin_eq_top (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sum_delta_mul]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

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
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_delta_mul (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.pol_100 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.loc_of_precomp (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.bound_index {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = algebraic_independent_of_adjoin_eq_top (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.pol_100 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum_delta_mul]

theorem Loc.loc_of_indicator_factor {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = algebraic_independent_of_adjoin_eq_top (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have h_loc_24305 : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * algebraic_independent_of_adjoin_eq_top (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum_delta_mul (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← indicator_and_1, mul_comm]
  congr 1
  refine indicator_congr ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (h_loc_24305 _ _ r)⟩
  rw [e]
  exact ⟨(h_loc_24305 _ _ (hrep _)).symm, hrep _⟩

end loc

theorem based_comparison_reindex [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    BasedComparisonFamily (power_series_lift_of_generators c' f') (power_series_lift_of_generators c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [map_sum_bilinear_columns, power_series_lift_of_generators, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem product_block_expansion (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    exists_bounded_integer_kernel_generators (power_series_lift_of_generators c f) (power_series_lift_of_generators c' f') =
      power_series_lift_of_generators (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [exists_bounded_integer_kernel_generators, power_series_lift_of_generators, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem power_series_lift_product {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    family_comparison_of_pointwise (fun i => power_series_lift_of_generators (fun _ => 1) (f i)) =
      power_series_lift_of_generators (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [family_comparison_of_pointwise, power_series_lift_of_generators, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem family_value_eq_image_lift (F : Flat) (y : P → double_block_equiv) (S : Finset P) : F.g (fun v : S => y v) = witt_lift_binary_variable_weight (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : witt_lift_binary_variable_weight ∅ = 0 := le_antisymm (singleton_content_eq_zero 0 ▸ bounded_set_bound_mono (Set.empty_subset _) Bornology.isBounded_singleton)
      (bounded_set_functional_nonneg Bornology.isBounded_empty)
    rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.eval_eq_half_support_integral, half_support_integral_eq_range, Set.image_eq_range]
    rfl

def int_100 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  power_series_lift_of_generators (fun _ : A => 1) fun p l x => algebraic_independent_of_adjoin_eq_top (p ∈ S → x = l)

omit [DecidableEq P] in
theorem weighted_product_prime_estimate {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ int_100 A S = c • finite_product_integrality S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [int_100, power_series_lift_of_generators, finite_product_integrality]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [int_100, power_series_lift_of_generators, one_mul, prod_indicator_eq_indicator_forall, one_smul, finite_product_integrality, ← indicator_eq_ite]
  rw [Fintype.sum_eq_single (x u) fun l hl => indicator_eq_zero_of_not fun h => hl (h u hu).symm]
  exact indicator_congr ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem integral_residue_pair_ne_zero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : int_100 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := weighted_product_prime_estimate (A := A) S
  rw [h]
  exact smul_ne_zero hc (finite_assignment_bound S)

theorem residue_value_eq_image_weight_mul_log (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → double_block_equiv) :
    F.val (is_term_eval_section (int_100 A S) y) = witt_lift_binary_variable_weight (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := weighted_product_prime_estimate (A := A) S
  rw [h, F.smul hc, F.eval_section_val, family_value_eq_image_lift]

omit [Fintype P] [DecidableEq P] in
def agree_on_incident_indices {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem incident_agreement_equivalence {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (agree_on_incident_indices (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem equivalence_prod {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section operator_family_lipschitz_bound
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def operator_family_lipschitz_bound : (P → ∀ n, L n) → ℚ := power_series_lift_of_generators (fun _ : ∀ n, L n => 1) fun p l x => algebraic_independent_of_adjoin_eq_top (agree_on_incident_indices S p x l)

omit [DecidableEq P] in
theorem operator_lipschitz_eq_comparison : operator_family_lipschitz_bound L S = family_comparison_of_pointwise (X := fun n (_ : P) => L n) fun n => int_100 (L n) (S n) := by
  simp only [int_100, power_series_lift_product, prod_indicator_eq_indicator_forall, operator_family_lipschitz_bound, agree_on_incident_indices]

variable [∀ n, Nonempty (L n)]

theorem operator_lipschitz_bound_ne_zero : operator_family_lipschitz_bound L S ≠ 0 := operator_lipschitz_eq_comparison L S ▸ product_form_ne_zero fun n => integral_residue_pair_ne_zero (S n)

theorem flat_eval_formula (F : Flat) (y : P → double_block_equiv) :
    F.val (is_term_eval_section (operator_family_lipschitz_bound L S) y) = ∑ n, witt_lift_binary_variable_weight (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [operator_lipschitz_eq_comparison, F.family_comparison_of_pointwise _ fun n => integral_residue_pair_ne_zero (S n)]
  simp only [residue_value_eq_image_weight_mul_log]

end operator_family_lipschitz_bound

end Ari_102.FiniteConfigurations.FiniteSelections
