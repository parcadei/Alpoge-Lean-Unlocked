module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201
public import Q.ExistsUniversalSupportPolynomial_M29380
import P.OneLeWeightedTensor_M64093

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace MonotoneTensorFunctional
variable {P Q : Type} (F : MonotoneTensorFunctional P)

@[ext] theorem ext {F G : MonotoneTensorFunctional P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem val_100 (y : V → P) : F.val (is_term_eval_section (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) y) = 0 := by
  have h1 : BasedComparisonFamily (exists_bounded_integer_kernel_generators (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (FieldValuedPoint.tendsto_of_flat_valuation_transfer V)) (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) := BasedComparisonFamily.sub' (fun _ _ => ()) fun _ =>
      mul_one 1
  have h2 : BasedComparisonFamily (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (exists_bounded_integer_kernel_generators (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (FieldValuedPoint.tendsto_of_flat_valuation_transfer V)) := BasedComparisonFamily.sub' (fun _ _ => ((), ())) fun
      _ =>
    (mul_one 1).symm
  have := F.mul _ _ y FieldValuedPoint.one_ne_zero' FieldValuedPoint.one_ne_zero'
  linarith [F.mono _ _ y h1 (siegel_product_ne_zero FieldValuedPoint.one_ne_zero' FieldValuedPoint.one_ne_zero'), F.mono _ _ y h2
      FieldValuedPoint.one_ne_zero']

private theorem section_val_empty [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (is_term_eval_section T y) = 0 :=
  F.number_field_polynomial_of_local_data T y fun u => isEmptyElim u

theorem nonneg_of_invariant_approximation (x : IsCompatibleSplitIndex P) : 0 ≤ F.val x := by
  obtain ⟨V, X, T, y⟩ := x
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).ge
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (section_val_empty F T y).ge
  have h := BasedComparisonFamily.product_comparison_of_ne_zero (fun (_ : V) (_ : Unit) => (1 : ℚ)) hT
  simp only [prod_const_one] at h
  exact (val_100 F y).ge.trans (F.mono _ _ y h FieldValuedPoint.one_ne_zero')

theorem exists_residue_specialization {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S T) (y : V → P) :
    F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := by
  by_cases hS : S = 0
  · subst hS; rw [F.zero]; exact F.nonneg_of_invariant_approximation _
  exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : rational_weight_compatibility S T) (y : V → P) :
    F.val (is_term_eval_section S y) = F.val (is_term_eval_section T y) :=
  le_antisymm (F.exists_residue_specialization h.1.exists_residue_specialization y) (F.exists_residue_specialization h.2.exists_residue_specialization y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (is_term_eval_section (c • T) y) = F.val (is_term_eval_section T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [section_val_empty, section_val_empty]
  exact le_antisymm (F.exists_residue_specialization (BasedComparisonFamily.smul c T) y)
    (by simpa [smul_smul, hc] using F.exists_residue_specialization (BasedComparisonFamily.smul c⁻¹ (c • T)) y)

theorem mat_101 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (is_term_eval_section (exists_bounded_integer_kernel_generators S T) y) ≤ F.val (is_term_eval_section S y) + F.val (is_term_eval_section T y) := by
  by_cases hST : S = 0 ∨ T = 0
  · have : exists_bounded_integer_kernel_generators S T = 0 := by rcases hST with rfl | rfl <;> funext z <;> simp [exists_bounded_integer_kernel_generators]
    rw [this, F.zero]; exact      add_nonneg (F.nonneg_of_invariant_approximation _) (F.nonneg_of_invariant_approximation _)
  push_neg at hST
  exact (F.mul S T y hST.1 hST.2).le

private theorem value_zero_of_one {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (is_term_eval_section S
    y) = 0 :=
  le_antisymm ((F.exists_residue_specialization (BasedComparisonFamily.sub' (T := FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (fun _ _ => ()) fun x => by simp [h, FieldValuedPoint.tendsto_of_flat_valuation_transfer])
      y).trans
    (val_100 F y).le) (F.nonneg_of_invariant_approximation _)

private theorem value_tensor_product {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype
    (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (is_term_eval_section (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (is_term_eval_section (T
        i) y) := by
  choose w hw using fun i => Function.ne_iff.1 (h i)
  have eva_108 (s : Finset ι) : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 := fun
      hs => by
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 (congrFun hs fun v i => w i v)
    exact hw i hi
  induction s using Finset.induction_on with
  | empty => simpa using value_zero_of_one F (fun z => by simp) y
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) (eva_108 s)]
    refine le_antisymm (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v x => (x j, x)) fun x => ?_) y)
      (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v x => Function.update x.2 j x.1) fun x => ?_) y)
    · simp [exists_bounded_integer_kernel_generators, prod_insert hj]
    · simp only [exists_bounded_integer_kernel_generators, prod_insert hj, Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by simp [Function.update_of_ne
          (ne_of_mem_of_not_mem hi hj)])

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X
    i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (is_term_eval_section (family_comparison_of_pointwise T) y) = ∑ i, F.val (is_term_eval_section (T i) y) :=
  value_tensor_product F T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (is_term_eval_section (exists_uniform_valuation_bound_of_is_algebraic n T) y) = n * F.val
    (is_term_eval_section T y) := by
  by_cases hT : T = 0
  · subst hT
    rw [F.zero, mul_zero]
    rcases n with _ | n
    · exact value_zero_of_one F (fun z => by simp [exists_uniform_valuation_bound_of_is_algebraic]) y
    · have : exists_uniform_valuation_bound_of_is_algebraic (n + 1) (0 : (∀ v, X v) → ℚ) = 0 := funext fun z => by simp [exists_uniform_valuation_bound_of_is_algebraic]
      rw [this, F.zero]
  rw [tensor_power_eq_family_comparison, F.family_comparison_of_pointwise _ fun _ => hT]
  simp

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (is_term_eval_section (Ari_102.push h T) y) = F.val (is_term_eval_section T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT
    rw [show Ari_102.push h (0 : (∀ v, X v) → ℚ) = 0 from rfl, F.zero, F.zero]
  exact F.push h T y hT

theorem weighted_pullback_factorization [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V →
    V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T (y ∘ h)) := by
  by_cases hT : T = 0
  · have : S = 0 := funext fun z => by simp [hS, hT]
    rw [this, F.zero]; exact F.nonneg_of_invariant_approximation _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push']
  refine F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis a (fun v' x v => if wed_100 : h v = v' then r v (wed_100 ▸ x) else t v) fun z => ?_) y
  rw [hS z]; simp [Ari_102.push]

theorem tensor_sum_comparison [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' →
    Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (is_term_eval_section (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (is_term_eval_section S (y ∘ .inl)) + F.val (is_term_eval_section T (y ∘ .inr)) := by
  apply le_antisymm
  · set S₁ : (∀ w, W w) → ℚ := fun z => S fun v => l v (z (.inl v))
    set T₁ : (∀ w, W w) → ℚ := fun z => T fun v => r v (z (.inr v))
    refine (F.exists_residue_specialization (BasedComparisonFamily.sub' (T := exists_bounded_integer_kernel_generators S₁ T₁) (fun _ x => (x, x)) fun z => rfl) y).trans
      ((F.mat_101 _ _ y).trans (add_le_add ?_ ?_))
    · exact F.weighted_pullback_factorization Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun z => by simp [S₁]) y
    · exact F.weighted_pullback_factorization Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun z => by simp [T₁]) y
  · rw [← F.push', ← F.push', ← F.mul _ _ _ (push_ne_zero hS _) (push_ne_zero hT _)]
    refine F.exists_residue_specialization (BasedComparisonFamily.sub' (fun w p => match w with
      | .inl v => (l v).symm (p.1 v)
      | .inr v => (r v).symm (p.2 v)) fun z => ?_) y
    simp [exists_bounded_integer_kernel_generators, Ari_102.push]

private theorem value_product_estimate {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c :
    ℝ) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact section_val_empty F _ y
  · have : finite_product_integrality (A := A) S = 0 := funext fun z => isEmptyElim (z v)
    rw [this, F.zero]

private theorem eval_section_value (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem is_unit_at_pow {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (is_term_eval_section (finite_product_integrality (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (finite_product_weight_compatibility _ n) y, F.pow]

protected theorem exists_adjoin_coeffs_of_valuation_cover {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact value_product_estimate F _ _ y
  have hg : 0 ≤ F.g y := div_nonneg (F.nonneg_of_invariant_approximation _) (Real.log_nonneg one_le_two)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (FieldValuedPoint.nonpos_of_nonneg_mul_le (c := F.g y * Real.log 2) fun
      n => ?_))
  obtain ⟨k, h1, h2⟩ : ∃ k, 2 ^ k ≤ Fintype.card A ^ n ∧ Fintype.card A ^ n < 2 ^ (k + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (pow_ne_zero _ Fintype.card_ne_zero), Nat.lt_pow_succ_log_self
        one_lt_two _⟩
  have e1 := F.exists_residue_specialization (tensor_comparison_of_card_le (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).exists_residue_specialization y
  have e2 := F.exists_residue_specialization (tensor_comparison_of_card_le (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using
      h2.le)).exists_residue_specialization y
  have r1 := Real.log_le_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (Fintype.card A :
      ℝ) ^ n)
  have r2 := Real.log_le_log (by positivity) (by exact_mod_cast h2.le : (Fintype.card A : ℝ) ^ n ≤
      2 ^ (k + 1))
  rw [is_unit_at_pow, is_unit_at_pow, eval_section_value] at e1 e2
  rw [Real.log_pow, Real.log_pow] at r1 r2
  push_cast at e2 r2
  rw [← Nat.abs_cast n, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left r2 hg, mul_le_mul_of_nonneg_left r1 hg]

theorem eval_section_val {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact value_product_estimate F S _ y
  rw [← F.exists_adjoin_coeffs_of_valuation_cover]
  refine le_antisymm (F.weighted_pullback_factorization Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_)
      y) ?_
  · simp [finite_product_integrality]
  · refine (F.push' Subtype.val _ y).symm.trans_le (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v x => if wed_100 : v ∈ S then x
      ⟨v, wed_100⟩ else a₀) fun z => ?_) y)
    simp +contextual [finite_product_integrality, Ari_102.push]

theorem g_nonneg_1 (y : V → P) : 0 ≤ F.g y :=
  div_nonneg (F.nonneg_of_invariant_approximation _) (Real.log_nonneg one_le_two)

theorem growth_subalgebra_mono_1 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range
    y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [MonotoneTensorFunctional.g, section_val_empty, zero_div]; exact F.g_nonneg_1 y'
  choose f hf using fun v => h ⟨v, rfl⟩
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  unfold MonotoneTensorFunctional.g
  gcongr
  rw [← F.push']
  exact F.exists_residue_specialization (FieldValuedPoint.based_comparison_push_1 f) y'

theorem value_eq_of_range_eq [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range
    y') :
    F.g y = F.g y' :=
  le_antisymm (F.growth_subalgebra_mono_1 h.le) (F.growth_subalgebra_mono_1 h.ge)
theorem pair_indicator_eq_if {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.eval_section_val, MonotoneTensorFunctional.d, F.value_eq_of_range_eq (y' := ![y u, y v])]
  ext p
  simp [Fin.exists_fin_two, eq_comm]
  exact or_comm

protected theorem eval_section_eq_edge_sum {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (is_term_eval_section
        (eval_section_eq_edge_sum en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [FieldValuedPoint.edge_sum_eq_family_comparison, F.family_comparison_of_pointwise _ fun e => finite_assignment_bound _]
  simp only [F.pair_indicator_eq_if]

theorem degree_nonneg_of_frame (p q : P) : 0 ≤ F.d p q :=
  F.g_nonneg_1 _
theorem dist_self_1 (p : P) : F.d p p = 0 := by
  rw [MonotoneTensorFunctional.d, MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun i j => by fin_cases i <;> fin_cases j <;> rfl, zero_div]

theorem dist_comm_1 (p q : P) : F.d p q = F.d q p :=
  F.value_eq_of_range_eq (by ext r; simp [Fin.exists_fin_two, or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠
    0 → x v ∈ A) :
    F.val (is_term_eval_section T (Function.update y v q)) ≤ F.val (is_term_eval_section T y) + Real.log A.card * F.d (y v) q := by
  have e1 : Function.update y v q = (fun w : Option V => w.elim q y) ∘ Function.update some v
      none := by
    rw [Function.comp_update]; rfl
  rw [e1, ← F.push']
  refine (F.exists_residue_specialization (tensor_comparison.push_kernel_generators T some v none A hA).exists_residue_specialization _).trans ((F.mat_101 _ _ _).trans ?_)
  rw [F.push', F.pair_indicator_eq_if, Fintype.card_fin, mul_comm (F.d _ _)]
  rfl

theorem eval_section_le_log_card_sum (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀
    v, x v ∈ A v) :
    F.val (is_term_eval_section T y') ≤ F.val (is_term_eval_section T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (is_term_eval_section T (s.piecewise y' y)) ≤
      F.val (is_term_eval_section T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.piecewise_insert, sum_insert ha]
      refine (F.move T _ a (y' a) (A a) fun x hx => hA x hx a).trans ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha]
      linarith
  simpa using key univ

theorem dist_triangle_1 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (finite_product_integrality (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ
      _
  rw [show Function.update ![p, q] 1 r = ![p, r] by ext i; fin_cases i <;> simp, eval_section_value F,
      eval_section_value F] at h
  simp at h
  change F.d p r * _ ≤ F.d p q * _ + _ * F.d q r at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

theorem dist_le_configuration_bound (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y :=
  F.growth_subalgebra_mono_1 (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [⟨u, rfl⟩, ⟨v, rfl⟩])

theorem configuration_bound_le_sum (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.eval_section_le_log_card_sum (finite_product_integrality (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ)
    fun _ _ _ => mem_univ _
  rw [eval_section_value F y, F.number_field_polynomial_of_local_data (finite_product_integrality (A := Bool) (univ : Finset V)) (fun _ => p) fun _ _ => rfl,
    zero_add] at h
  simp [← mul_sum] at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

private theorem lev_100 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (is_term_eval_section S y) ≤ b)
    (hT : F.val (is_term_eval_section T y) ≤ b) : F.val (is_term_eval_section (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg_1 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · subst h1; rw [zero_add]; linarith
  by_cases h2 : T = 0
  · subst h2; rw [add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.nonneg_of_invariant_approximation (is_term_eval_section S y)]
  refine (F.add S T y h1 h2 h3).trans ?_
  rw [eval_section_value]; linarith [max_le hS hT]

private theorem value_sum_le_log_bound {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (is_term_eval_section (T i) y) ≤ b) :
    F.val (is_term_eval_section (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | eva_108
    · rw [sum_empty, F.zero]; simpa using hb
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hs) eva_108.card_pos)
      simpa using h i (mem_singleton_self i)
  | succ m ih =>
    obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    rw [pow_succ] at hs
    have h1 : #(s \ t) ≤ 2 ^ m := by rw [card_sdiff_of_subset polynomial_criterion_of_level_bounds]; omega
    have h2 : #t ≤ 2 ^ m := by omega
    rw [← sum_sdiff polynomial_criterion_of_level_bounds]
    refine (lev_100 F _ _ y (ih _ h1 fun i hi => h i (sdiff_subset hi))
      (ih _ h2 fun i hi => h i (polynomial_criterion_of_level_bounds hi))).trans_eq ?_
    push_cast; ring

theorem exponential_evaluation_bound (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS :
    S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (is_term_eval_section (S + T) y) / G) ≤
      Real.exp (F.val (is_term_eval_section S y) / G) + Real.exp (F.val (is_term_eval_section T y) / G) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [section_val_empty, zero_div, Real.exp_zero]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, F.val (is_term_eval_section S y) = G * a := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b, F.val (is_term_eval_section T y) = G * b := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  have ha0 : 0 ≤ a := by nlinarith [F.nonneg_of_invariant_approximation (is_term_eval_section S y)]
  rw [ha, hb, mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ h0.ne']
  set L := Real.log (Real.exp a + Real.exp b)
  have hL : a ≤ L := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos b])
  refine FiniteModularCombinatorics.le_of_pow_le_polynomial_mul_pow (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, h_le_2487⟩ := FieldValuedPoint.product_comparison_family S T n
  have key : ∀ k ∈ range (n + 1), F.val (is_term_eval_section (W k) y) ≤ G * (n * L) := by
    intro k hk
    refine ((F.exists_residue_specialization (h_le_2487 k) y).trans (F.mat_101 _ _ y)).trans ?_
    refine (add_le_add le_rfl (F.mat_101 (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic (n - k) T) y)).trans ?_
    rw [F.exists_adjoin_coeffs_of_valuation_cover, F.pow, F.pow, ha, hb, Fintype.card_coe, card_powersetCard, card_univ,
        Fintype.card_fin]
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1
        (mem_range.1 hk))
    have c2 : Real.log (Real.exp a ^ k * Real.exp b ^ (n - k) * n.choose k) ≤ n * L := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      apply single_le_sum _ hk
      intros; positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.log_exp, Real.log_exp] at c2
    nlinarith [mul_le_mul_of_nonneg_left c2 h0.le, mul_le_mul_of_nonneg_right hG (Real.log_nonneg
        hC)]
  have hsum := value_sum_le_log_bound F W y (mul_nonneg h0.le (mul_nonneg n.cast_nonneg (ha0.trans hL)))
      (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) key
  rw [← hW, F.pow] at hsum
  have hm := Real.log_le_log (by positivity) (by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero)
        zero_le_two :
      (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1))
  rw [Real.log_pow] at hm
  rw [pow_one, ← Real.exp_nat_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * (n + 1)),
    ← Real.exp_log (by positivity : 0 < Real.exp a + Real.exp b), ← Real.exp_nat_mul, ←
        Real.exp_add,
    Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ h0]
  have h5 := mul_le_mul_of_nonneg_right hG (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 1))
    (Real.log_nonneg one_le_two))
  push_cast at hsum hm h5
  show _ ≤ (_ + _ * L) * G
  nlinarith [mul_le_mul_of_nonneg_left hm h0.le]

theorem exp_value_sum_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V →
    P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (is_term_eval_section (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (is_term_eval_section (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [sum_cons, sum_cons]
    by_cases h1 : T i = 0
    · rw [h1, zero_add, F.zero, zero_div, Real.exp_zero]; linarith
    by_cases h2 : ∑ j ∈ s, T j = 0
    · rw [h2, add_zero]
      linarith [sum_nonneg fun j (_ : j ∈ s) => (Real.exp_pos (F.val (is_term_eval_section (T j) y) / G)).le]
    exact (F.exponential_evaluation_bound _ _ y hG h0 h1 h2).trans (add_le_add le_rfl ih)

theorem bound_of_disjoint_prime_supports {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (is_term_eval_section (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (is_term_eval_section (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by by_contra! hc; exact h0 (by simp [hc])
  have hs0 : 0 ≤ s := (F.nonneg_of_invariant_approximation _).trans (h i hi)
  have hT (j) : F.val (is_term_eval_section (T j) y) ≤ s := by
    by_cases hj : T j = 0
    · rw [hj, F.zero]; exact hs0
    · exact h j hj
  rcases (F.g_nonneg_1 y).eq_or_lt with hg0 | h_lt_593
  · rw [← hg0, zero_mul, add_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [section_val_empty]; exact hs0
    have := F.exists_residue_specialization (BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover (∑ i, T i) id fun x _ => ⟨x, rfl⟩) y
    rw [F.exists_adjoin_coeffs_of_valuation_cover, ← hg0, zero_mul] at this
    linarith
  haveI : Nonempty ι := ⟨i⟩
  have := Real.log_le_log (Real.exp_pos _) ((F.exp_value_sum_le univ univ_nonempty T y le_rfl h_lt_593).trans
    (sum_le_card_nsmul univ _ _ fun j _ => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hT j)
        h_lt_593.le)))
  rw [Real.log_exp, card_univ, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp,
    div_le_iff₀ h_lt_593, add_mul, div_mul_cancel₀ _ h_lt_593.ne'] at this
  linarith

theorem evaluation_sum_bound {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (is_term_eval_section (T i) y) ≤
        s) :
    F.val (is_term_eval_section (deriv_eq_sum_of_weighted_sum T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, h_le_6181⟩ := exists_tensor_sum_decomposition T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]; exact add_nonneg hs (mul_nonneg (F.g_nonneg_1 y) (Real.log_natCast_nonneg _))
  exact F.bound_of_disjoint_prime_supports S y (fun i _ => (F.exists_residue_specialization (h_le_6181 i).exists_residue_specialization y).trans (h i)) h0

theorem valuation_le_section {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (is_term_eval_section (T i) y) ≤ F.val (is_term_eval_section (deriv_eq_sum_of_weighted_sum T)
        y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [section_val_empty, section_val_empty]
  exact F.exists_residue_specialization (tensor_comparison.tensor_comparison_component_sum T i).exists_residue_specialization y

theorem functional_bound_of_perturbation {x : IsCompatibleSplitIndex P} {N r : ℝ} (hN : x.has_real_bound N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.eval_section_le_log_card_sum x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  calc ∑ v, Real.log (A v).card * F.d (x.y v) (y' v) ≤ ∑ v, Real.log (A v).card * r :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)
    _ = r * ∑ v, Real.log (A v).card := by rw [mul_sum]; simp [mul_comm]
    _ ≤ r * N := mul_le_mul_of_nonneg_left hN hr

theorem value_le_radius_mul_bound {x : IsCompatibleSplitIndex P} {N r : ℝ} (hN : x.has_real_bound N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y
    v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.functional_bound_of_perturbation (x := { x with y := fun _ => p }) hN x.y hr h
  rwa [F.number_field_polynomial_of_local_data x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def exi_108 (f : Q → P) : MonotoneTensorFunctional Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  number_field_polynomial_of_local_data T y h := F.number_field_polynomial_of_local_data T _ fun u v => congrArg f (h u v)

@[simp] theorem pullback_val_eval (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.exi_108 f).val (is_term_eval_section T y) = F.val (is_term_eval_section T (f ∘ y)) := rfl
@[simp] theorem pullback_function_apply (f : Q → P) (y : V → Q) : (F.exi_108 f).g y = F.g (f ∘ y) := rfl
@[simp] theorem pullback_distance (f : Q → P) (p q : Q) : (F.exi_108 f).d p q = F.d (f p) (f q) := by
  unfold MonotoneTensorFunctional.d
  rw [pullback_function_apply]
  congr 1
  ext i; fin_cases i <;> rfl
theorem dist_le_of_observable_family_close.exi_108 {O : GrowthScale} {F : MonotoneTensorFunctional P} (h : F.dist_le_of_observable_family_close O) (f : Q → P) : (F.exi_108 f).dist_le_of_observable_family_close O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact h S T (f ∘ y) h1 h2 h3 h4 h5

def eval_weighted_homogeneous_scale (c : ℝ) (hc : 0 ≤ c) : MonotoneTensorFunctional P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  number_field_polynomial_of_local_data T y h := by rw [F.number_field_polynomial_of_local_data T y h, mul_zero]

@[simp] theorem weighted_scale_apply (c : ℝ) (hc : 0 ≤ c) (x : IsCompatibleSplitIndex P) : (F.eval_weighted_homogeneous_scale c hc).val x = c * F.val
    x := rfl
@[simp] theorem scale_weight_apply (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.eval_weighted_homogeneous_scale c hc).g y = c * F.g y :=
  mul_div_assoc _ _ _
@[simp] theorem scaled_distance_eq (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.eval_weighted_homogeneous_scale c hc).d p q = c * F.d p q :=
  F.scale_weight_apply c hc ![p, q]
theorem dist_le_of_observable_family_close.eval_weighted_homogeneous_scale {O : GrowthScale} {F : MonotoneTensorFunctional P} (h : F.dist_le_of_observable_family_close O) (c : ℝ) (hc : 0 ≤ c) : (F.eval_weighted_homogeneous_scale c hc).dist_le_of_observable_family_close
    O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact mul_le_mul_of_nonneg_left (h S T y h1 h2 h3 h4 h5) hc

theorem analytic_bounds_of_eventually {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → MonotoneTensorFunctional P) (f : IsCompatibleSplitIndex P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : MonotoneTensorFunctional P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).dist_le_of_observable_family_close O) → F.dist_le_of_observable_family_close O := by
  refine ⟨⟨f, fun y => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero
      y).symm),
    fun S T y hST hS => le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y hST hS,
    fun S T y hS hT => tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y
        hS hT).symm),
    fun k T y hT => tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push k T y hT).symm),
    fun S T y hS hT hST => le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _))
      fun i => (G i).add S T y hS hT hST,
    fun T y hy => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).number_field_polynomial_of_local_data T y
        hy).symm)⟩,
    rfl, ?_⟩
  intro O hO V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y h1 h2 h3 h4 h5)

theorem exists_pointwise_approximation {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → MonotoneTensorFunctional P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : MonotoneTensorFunctional P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).dist_le_of_observable_family_close O) → F.dist_le_of_observable_family_close O := by
  choose b hb using h
  have hlim (x : IsCompatibleSplitIndex P) : ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := by
    obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ∈ Set.Icc 0 R := by
      rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
      · exact ⟨0, .of_forall fun i => ⟨(G i).nonneg_of_invariant_approximation x, ((G i).number_field_polynomial_of_local_data x.T x.y fun u => isEmptyElim
          u).le⟩⟩
      refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.compatible_split_index_weight,
        (eventually_all.2 fun v => hb (x.y v₀) (x.y v)).mono fun i hi => ⟨(G i).nonneg_of_invariant_approximation x, ?_⟩⟩
      exact (G i).value_le_radius_mul_bound x.polynomial_weight_bounded (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v =>
        (hi v).trans ((le_abs_self _).trans
          (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ
              v)))
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (by rwa [Ultrafilter.coe_map, le_principal_iff])
    exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩
  choose f hf using hlim
  obtain ⟨F, rfl, hMod⟩ := analytic_bounds_of_eventually G f hf
  exact ⟨F, hf, hMod⟩

theorem tendsto_distance_of_pointwise {ι : Type*} {l : Filter ι} {G : ι → MonotoneTensorFunctional P} {F : MonotoneTensorFunctional P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) :=
  (h _).div_const (Real.log 2)

open Classical in
noncomputable def weighted_polynomial_size (y : V → P) (G : ℝ) (T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (is_term_eval_section T.f y) / G)

private theorem size_eq_exp_normalized_value (y : V → P) (G : ℝ) {T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V} (hT : T.f ≠ 0) :
    F.weighted_polynomial_size y G T = Real.exp (F.val (is_term_eval_section T.f y) / G) := by
  rw [weighted_polynomial_size, if_neg hT]

theorem weighted_size_germ_bound [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : FiniteModularCombinatorics.GermExpressionBound (F.weighted_polynomial_size
    y G) := by
  have e0 (T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V) (h : T.f = 0) : F.weighted_polynomial_size y G T = 0 := if_pos h
  have hnn (T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V) : 0 ≤ F.weighted_polynomial_size y G T := by unfold weighted_polynomial_size; positivity
  refine {
    mono := fun S T hST => ?_
    add := fun X _ S T => ?_
    zero := fun X _ => e0 _ rfl
    one := ?_
    mul := fun S T => ?_ }
  · by_cases hS : S.f = 0
    · rw [e0 S hS]; exact hnn T
    rw [size_eq_exp_normalized_value F y G hS, size_eq_exp_normalized_value F y G (BasedComparisonFamily.local_factor_congruence hST hS)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.exists_residue_specialization hST y) h0.le)
  · by_cases hS : S = 0
    · subst hS; rw [e0 (FiniteModularCombinatorics.first_factor_relation_of_product 0) rfl, zero_add, zero_add]
    by_cases hT : T = 0
    · subst hT; rw [e0 (FiniteModularCombinatorics.first_factor_relation_of_product 0) rfl, add_zero, add_zero]
    by_cases hST : S + T = 0
    · rw [e0 _ hST]; exact add_nonneg (hnn _) (hnn _)
    unfold weighted_polynomial_size
    rw [if_neg hST, if_neg hS, if_neg hT]
    exact F.exponential_evaluation_bound S T y hG h0 hS hT
  · rw [size_eq_exp_normalized_value F y G (T := 1) FieldValuedPoint.one_ne_zero', show F.val (is_term_eval_section (1 : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V).f y) = 0
      from
      val_100 F y, zero_div, Real.exp_zero]
  · by_cases hS : S.f = 0
    · rw [e0 S hS, zero_mul, e0]; show FiniteModularCombinatorics.exists_bounded_integer_kernel_generators S.f T.f = 0; funext z; simp [FiniteModularCombinatorics.exists_bounded_integer_kernel_generators, hS]
    by_cases hT : T.f = 0
    · rw [e0 T hT, mul_zero, e0]; show FiniteModularCombinatorics.exists_bounded_integer_kernel_generators S.f T.f = 0; funext z; simp [FiniteModularCombinatorics.exists_bounded_integer_kernel_generators, hT]
    rw [size_eq_exp_normalized_value F y G (T := S * T) (siegel_product_ne_zero hS hT), size_eq_exp_normalized_value F y G hS, size_eq_exp_normalized_value F y G hT,
      ← Real.exp_add, ← add_div]
    exact congrArg (fun t => Real.exp (t / G)) (F.mul S.f T.f y hS hT)

theorem weighted_size_distance [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    FiniteModularCombinatorics.d (F.weighted_polynomial_size y G) u v = F.d (y u) (y v) / G := by
  have e : FiniteModularCombinatorics.exists_universal_support_polynomial ℚ Bool u v v = finite_product_integrality (A := Bool) {u, v} := by
    funext z; simp [FieldValuedPoint.product_pair_eq_indicator, FiniteModularCombinatorics.exists_universal_support_polynomial, FiniteModularCombinatorics.indep_congr_1]
  have eva_108 : (FiniteModularCombinatorics.first_factor_relation_of_product (FiniteModularCombinatorics.exists_universal_support_polynomial ℚ Bool u v v)).f ≠ 0 := by rw [e]; exact finite_assignment_bound _
  have : F.val (is_term_eval_section (FiniteModularCombinatorics.first_factor_relation_of_product (FiniteModularCombinatorics.exists_universal_support_polynomial ℚ Bool u v v)).f y) = F.d (y u) (y v) * Real.log 2 := by
    show F.val (is_term_eval_section (FiniteModularCombinatorics.exists_universal_support_polynomial ℚ Bool u v v) y) = _
    rw [e, F.pair_indicator_eq_if, Fintype.card_bool, Nat.cast_ofNat]
  rw [FiniteModularCombinatorics.d, FiniteModularCombinatorics.g, size_eq_exp_normalized_value F y G eva_108, Real.log_exp, this]
  have := Real.log_pos one_lt_two
  field_simp

theorem pushforward_factor_comparison [Fintype P] [DecidableEq P] [Inhabited P] {φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ P → ℝ} (h :
    FiniteModularCombinatorics.GermExpressionBound φ) :
    ∃ F : MonotoneTensorFunctional P, ∀ x : IsCompatibleSplitIndex P, F.val x = Real.log (φ (FiniteModularCombinatorics.first_factor_relation_of_product (Ari_102.push x.y x.T))) :=
  ⟨FieldValuedPoint.monotone_tensor_functional h, fun x => rfl⟩

end MonotoneTensorFunctional

end Ari_102
