module
public import P.Bounded_M51105
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.is_intermediate_number_field
open MvPolynomial w_arith.V.EffectiveForm_1

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_of_lift (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_zero_1 : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem bounded_int_const (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm

private theorem bounded_of_variable_or_constant : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using bounded_int_const (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem bounded_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

private theorem bounded_add_2 (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem card_support_le_of_homogeneous (hP : Bounded_1 g P) : P.support.card ≤ 2 ^ g :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem quot_of_size_mono (h : Quo_100 N w x) (hN : N ≤ N') : Quo_100 N' w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ := h
  exact ⟨a, b, bounded_of_lift hN ha, bounded_of_lift hN hb, analytic_polynomial_condition_of_special_linear, hx⟩

theorem valuation_bound_of_nonzero_eval {P : MvPolynomial ι ℤ} (hP : Bounded_1 N P) : Quo_100 N w (aeval w P) :=
  ⟨P, 1, hP, bounded_of_variable_or_constant, by simp, by simp⟩

private theorem quot_of_size_zero : Quo_100 0 w (0 : K) :=
  ⟨0, 1, bounded_zero_1, bounded_of_variable_or_constant, by simp, by simp⟩

private theorem quotient_size_one : Quo_100 0 w (1 : K) :=
  ⟨1, 1, bounded_of_variable_or_constant, bounded_of_variable_or_constant, by simp, by simp⟩

theorem quotient_size_add (hx : Quo_100 N w x) (hy : Quo_100 N' w y) : Quo_100 (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_loc_513, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', bounded_add_2 (mv_polynomial_mul_bounded_add ha hb')
    (by simpa [Nat.add_comm] using mv_polynomial_mul_bounded_add hb ha'), bounded_of_lift (by omega) (mv_polynomial_mul_bounded_add hb hb'),
    by rw [map_mul]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear h_loc_513, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem quot_of_size_neg (hx : Quo_100 N w x) : Quo_100 N w (-x) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ := hx
  exact ⟨-a, b, bounded_neg ha, hb, analytic_polynomial_condition_of_special_linear, by rw [map_neg, ← hx]; ring⟩

theorem quot_size_sub (hx : Quo_100 N w x) (hy : Quo_100 N' w y) : Quo_100 (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact quotient_size_add hx (quot_of_size_neg hy)

theorem quot_size_mul (hx : Quo_100 N w x) (hy : Quo_100 N' w y) : Quo_100 (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_loc_513, hy⟩ := hy
  refine ⟨a * a', b * b', mv_polynomial_mul_bounded_add ha ha', mv_polynomial_mul_bounded_add hb hb',
    by rw [map_mul]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear h_loc_513, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem quot_of_size_div_of_common_denom (hx : Quo_100 N w x) (hy : Quo_100 N' w y) (h0 : y ≠ 0) :
    Quo_100 (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_loc_513, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero h_loc_513 h0
  refine ⟨a * b', b * a', mv_polynomial_mul_bounded_add ha hb', mv_polynomial_mul_bounded_add hb ha',
    by rw [map_mul]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem quotient_size_weighted_sum {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, Quo_100 N w (f j)) :
    Quo_100 (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (quot_of_size_zero : Quo_100 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := quotient_size_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact quot_of_size_mono hs (le_of_eq (by ring))

private theorem quot_of_size_pow (hx : Quo_100 N w x) (k : ℕ) : Quo_100 (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (quotient_size_one : Quo_100 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact quot_size_mul ih hx

private theorem quot_of_size_prod {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, Quo_100 (g j) w (f j)) : Quo_100 (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (quotient_size_one : Quo_100 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact quot_size_mul (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem quot_of_size_aeval {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 M P) (u : σ → K)
    (hu : ∀ j, Quo_100 N w (u j)) : Quo_100 (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have h_loc_5629 : ∀ α ∈ P.support, Quo_100 (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : Quo_100 M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : Bounded_1 M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        bounded_int_const _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using valuation_bound_of_nonzero_eval (w := w) hC
    have height_bound_prod : Quo_100 ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact quot_of_size_prod _ _ _ fun j _ => quot_of_size_pow (hu j) (α j)
    have exists_weighted_homogeneous_monic_relation : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N exists_weighted_homogeneous_monic_relation
    exact quot_of_size_mono (quot_size_mul hc height_bound_prod) (by omega)
  rw [P.as_sum, map_sum]
  exact quot_of_size_mono (quotient_size_weighted_sum _ _ h_loc_5629) (Nat.mul_le_mul_right _ (card_support_le_of_homogeneous hP))

end Corollaries_1.LogCotangent_1.is_intermediate_number_field
