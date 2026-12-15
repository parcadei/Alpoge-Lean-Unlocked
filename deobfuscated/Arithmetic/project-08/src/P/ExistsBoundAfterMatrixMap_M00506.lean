module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201
public import Q.ExistsUniversalSupportPolynomial_M29380
import P.OneLeWeightedTensor_M64093

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace MonotoneTensorFunctional
variable {P Q : Type} (F : MonotoneTensorFunctional P)

@[ext] theorem ext {F G : MonotoneTensorFunctional P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem val_100 (y : V → P) : F.val (is_term_eval_section (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) y) = 0 := by
  have h0 := FieldValuedPoint.one_ne_zero' (V := V)
  have h1 : BasedComparisonFamily (exists_bounded_integer_kernel_generators (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (FieldValuedPoint.tendsto_of_flat_valuation_transfer V)) (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) :=
    BasedComparisonFamily.sub' (fun _ _ => ()) fun _ => by simp [exists_bounded_integer_kernel_generators, FieldValuedPoint.tendsto_of_flat_valuation_transfer]
  have h2 : BasedComparisonFamily (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (exists_bounded_integer_kernel_generators (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (FieldValuedPoint.tendsto_of_flat_valuation_transfer V)) :=
    BasedComparisonFamily.sub' (fun _ _ => ((), ())) fun _ => by simp [exists_bounded_integer_kernel_generators, FieldValuedPoint.tendsto_of_flat_valuation_transfer]
  have := le_antisymm (F.mono _ _ y h1 (siegel_product_ne_zero h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith

private theorem section_val_empty [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (is_term_eval_section T y) = 0 :=
  F.number_field_polynomial_of_local_data T y fun u => isEmptyElim u

private theorem eval_section_nonneg (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.val (is_term_eval_section T y) := by
  by_cases hT : T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.section_val_empty]
  have h : BasedComparisonFamily (FieldValuedPoint.tendsto_of_flat_valuation_transfer V) T := by
    convert BasedComparisonFamily.product_comparison_of_ne_zero (X := fun _ : V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [FieldValuedPoint.tendsto_of_flat_valuation_transfer]
  exact (F.val_100 y).symm.trans_le (F.mono _ _ y h FieldValuedPoint.one_ne_zero')

theorem nonneg_of_invariant_approximation (x : IsCompatibleSplitIndex P) : 0 ≤ F.val x := F.eval_section_nonneg x.T x.y

theorem exists_residue_specialization {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : BasedComparisonFamily S T) (y : V → P) :
    F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]; exact F.nonneg_of_invariant_approximation _
  · exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : rational_weight_compatibility S T) (y : V → P) :
    F.val (is_term_eval_section S y) = F.val (is_term_eval_section T y) := le_antisymm (F.exists_residue_specialization h.1.exists_residue_specialization y) (F.exists_residue_specialization h.2.exists_residue_specialization y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (is_term_eval_section (c • T) y) = F.val (is_term_eval_section T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.section_val_empty, F.section_val_empty]
  refine le_antisymm (F.exists_residue_specialization (BasedComparisonFamily.smul c T) y) (F.exists_residue_specialization ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using BasedComparisonFamily.smul c⁻¹ (c • T)

theorem mat_101 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (is_term_eval_section (exists_bounded_integer_kernel_generators S T) y) ≤ F.val (is_term_eval_section S y) + F.val (is_term_eval_section T y) := by
  by_cases h : exists_bounded_integer_kernel_generators S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.nonneg_of_invariant_approximation _) (F.nonneg_of_invariant_approximation _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [exists_bounded_integer_kernel_generators])

private theorem value_zero_of_one {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (is_term_eval_section S y) = 0 :=
  le_antisymm ((F.exists_residue_specialization (BasedComparisonFamily.sub' (T := FieldValuedPoint.tendsto_of_flat_valuation_transfer V) (fun _ _ => ()) h) y).trans (F.val_100 y).le) (F.nonneg_of_invariant_approximation _)

private theorem value_tensor_product {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (is_term_eval_section (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (is_term_eval_section (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.value_zero_of_one (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0 : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.exists_residue_specialization (BasedComparisonFamily.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, exists_bounded_integer_kernel_generators, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (is_term_eval_section (family_comparison_of_pointwise T) y) = ∑ i, F.val (is_term_eval_section (T i) y) := F.value_tensor_product T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (is_term_eval_section (exists_uniform_valuation_bound_of_is_algebraic n T) y) = n * F.val (is_term_eval_section T y) := by
  by_cases hT : T ≠ 0
  · rw [tensor_power_eq_family_comparison, F.family_comparison_of_pointwise _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.value_zero_of_one (fun _ => by simp [exists_uniform_valuation_bound_of_is_algebraic]) y
  · rw [show exists_uniform_valuation_bound_of_is_algebraic (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [exists_uniform_valuation_bound_of_is_algebraic], F.zero]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (is_term_eval_section (Ari_102.push h T) y) = F.val (is_term_eval_section T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT

theorem weighted_pullback_factorization [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V → V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T (y ∘ h)) := by
  by_cases hT : T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.nonneg_of_invariant_approximation _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.exists_residue_specialization (BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis a (fun v' x v => if wed_100 : h v = v' then r v (wed_100 ▸ x) else t v) fun z => ?_) y
  simp [hS, Ari_102.push]

theorem tensor_sum_comparison [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (is_term_eval_section (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v))) y) =
      F.val (is_term_eval_section S (y ∘ .inl)) + F.val (is_term_eval_section T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.exists_residue_specialization (T := exists_bounded_integer_kernel_generators (fun z : ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z : ∀ v, W v => T fun v => r v (z (.inr v))) (BasedComparisonFamily.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.mat_101 _ _ y).trans (add_le_add
      (F.weighted_pullback_factorization Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.weighted_pullback_factorization Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (push_ne_zero hS _) (push_ne_zero hT _)]
    refine F.exists_residue_specialization (BasedComparisonFamily.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [exists_bounded_integer_kernel_generators, Ari_102.push]

private theorem value_product_estimate {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c : ℝ) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.section_val_empty _ y
  · rw [Subsingleton.elim (finite_product_integrality (A := A) S) 0]; exact F.zero y

private theorem eval_section_value (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem is_unit_at_pow {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (is_term_eval_section (finite_product_integrality (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (finite_product_weight_compatibility univ n) y, F.pow]

protected theorem exists_adjoin_coeffs_of_valuation_cover {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.value_product_estimate _ _ y
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have hg : 0 ≤ F.g y := div_nonneg (F.nonneg_of_invariant_approximation _) (Real.log_nonneg one_le_two)
  have hb := F.eval_section_value y
  have key : ∀ n : ℕ, |n * (F.val (is_term_eval_section (finite_product_integrality (A := A) (univ : Finset V)) y) - F.g y * Real.log (Fintype.card A))| ≤
      F.g y * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.exists_residue_specialization (tensor_comparison_of_card_le (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).exists_residue_specialization y
    have mem_subfield_of_algebraic_sequence := F.exists_residue_specialization (tensor_comparison_of_card_le (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using h2)).exists_residue_specialization y
    rw [F.is_unit_at_pow, F.is_unit_at_pow, hb] at u1 mem_subfield_of_algebraic_sequence
    have l1 : k * Real.log 2 ≤ n * Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have exists_square_decomposition_of_quartic : n * Real.log (Fintype.card A) ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have dot_product_singleton_words := mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic hg
    push_cast at mem_subfield_of_algebraic_sequence dot_product_singleton_words
    rw [abs_le]
    constructor <;> linarith
  have := FieldValuedPoint.nonpos_of_nonneg_mul_le fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem eval_section_val {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.value_product_estimate _ _ y
  rw [← F.exists_adjoin_coeffs_of_valuation_cover]
  refine le_antisymm (F.weighted_pullback_factorization Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [finite_product_integrality]
  · refine (F.push' Subtype.val (finite_product_integrality (A := A) (univ : Finset S)) y).symm.trans_le (F.exists_residue_specialization ?_ y)
    refine BasedComparisonFamily.sub' (fun v x => if wed_100 : v ∈ S then x ⟨v, wed_100⟩ else a₀) fun z => ?_
    unfold Ari_102.push finite_product_integrality
    congr 1
    refine propext ⟨fun H u hu v wed_100 => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, wed_100] using H ⟨u, hu⟩ (mem_univ _) ⟨v, wed_100⟩ (mem_univ _)
    · simpa using H u u.2 v v.2

theorem g_nonneg_1 (y : V → P) : 0 ≤ F.g y := div_nonneg (F.nonneg_of_invariant_approximation _) (Real.log_nonneg one_le_two)

theorem growth_subalgebra_mono_1 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.section_val_empty, zero_div]; exact F.g_nonneg_1 _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.exists_residue_specialization (FieldValuedPoint.based_comparison_push_1 f) y'

theorem value_eq_of_range_eq [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.growth_subalgebra_mono_1 h.le) (F.growth_subalgebra_mono_1 h.ge)
theorem pair_indicator_eq_if {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (is_term_eval_section (finite_product_integrality (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.eval_section_val, d, F.value_eq_of_range_eq (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]

protected theorem eval_section_eq_edge_sum {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (is_term_eval_section (eval_section_eq_edge_sum en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [FieldValuedPoint.edge_sum_eq_family_comparison]
  refine (F.family_comparison_of_pointwise _ (fun e => finite_assignment_bound _) y).trans (sum_congr rfl fun e _ => F.pair_indicator_eq_if ..)

theorem degree_nonneg_of_frame (p q : P) : 0 ≤ F.d p q := F.g_nonneg_1 _
theorem dist_self_1 (p : P) : F.d p p = 0 := by
  rw [d, g, F.number_field_polynomial_of_local_data _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]

theorem dist_comm_1 (p q : P) : F.d p q = F.d q p := F.value_eq_of_range_eq (by ext; simp [or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (is_term_eval_section T (Function.update y v q)) ≤ F.val (is_term_eval_section T y) + Real.log A.card * F.d (y v) q := by
  have h := F.exists_residue_specialization (tensor_comparison.push_kernel_generators T some v none A hA).exists_residue_specialization fun w => w.elim q y
  have hy : (fun w : Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.mat_101 _ _ _).trans_eq ?_)
  rw [F.push', F.pair_indicator_eq_if, Fintype.card_fin, mul_comm]
  rfl

theorem eval_section_le_log_card_sum (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (is_term_eval_section T y') ≤ F.val (is_term_eval_section T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (is_term_eval_section T (s.piecewise y' y)) ≤
      F.val (is_term_eval_section T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s wed_100 ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ wed_100] at this
      rw [piecewise_insert, sum_insert wed_100]
      linarith
  simpa using key univ

theorem dist_triangle_1 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (finite_product_integrality (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy : Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.eval_section_value, F.eval_section_value] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h

theorem dist_le_configuration_bound (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := F.growth_subalgebra_mono_1 (by simp [Set.insert_subset_iff])

theorem configuration_bound_le_sum (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.eval_section_le_log_card_sum (finite_product_integrality (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.number_field_polynomial_of_local_data _ (fun _ => p) fun _ _ => rfl, F.eval_section_value, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h

private theorem lev_100 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (is_term_eval_section S y) ≤ b)
    (hT : F.val (is_term_eval_section T y) ≤ b) : F.val (is_term_eval_section (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hu : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg_1 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2 : T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.nonneg_of_invariant_approximation (is_term_eval_section S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.eval_section_value y).le)

private theorem value_sum_le_log_bound {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (is_term_eval_section (T i) y) ≤ b) :
    F.val (is_term_eval_section (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl : s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff polynomial_criterion_of_level_bounds]
    refine (F.lev_100 _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (polynomial_criterion_of_level_bounds hi))).trans_eq ?_
    · rw [card_sdiff_of_subset polynomial_criterion_of_level_bounds]; omega
    · omega
    · push_cast; ring

theorem exponential_evaluation_bound (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS : S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (is_term_eval_section (S + T) y) / G) ≤
      Real.exp (F.val (is_term_eval_section S y) / G) + Real.exp (F.val (is_term_eval_section T y) / G) := by
  have ha := F.nonneg_of_invariant_approximation (is_term_eval_section S y)
  have hb := F.nonneg_of_invariant_approximation (is_term_eval_section T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.section_val_empty]
  set α := Real.exp (F.val (is_term_eval_section S y) / G) with hα
  set β := Real.exp (F.val (is_term_eval_section T y) / G) with hβ
  have hα1 : 1 ≤ α := Real.one_le_exp (by positivity)
  have h_le_1699 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.g_nonneg_1 y
  refine FiniteModularCombinatorics.le_of_pow_le_polynomial_mul_pow (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := FieldValuedPoint.product_comparison_family S T n
  have ten_101 : 1 ≤ (α + β) ^ n := one_le_pow₀ (by linarith)
  have h_le_2487 : ∀ k ∈ range (n + 1), F.val (is_term_eval_section (W k) y) ≤ G * Real.log ((α + β) ^ n) := fun k hk => by
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.exists_residue_specialization (hres k) y).trans ((F.mat_101 _ _ y).trans (add_le_add_right (F.mat_101 _ _ y) _))
    rw [F.exists_adjoin_coeffs_of_valuation_cover, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2 : α ^ k * β ^ (n - k) * n.choose k ≤ (α + β) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α ^ k * β ^ (n - k) * n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.value_sum_le_log_bound W y (mul_nonneg h0.le (Real.log_nonneg ten_101)) (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) h_le_2487
  have abv_100 : (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n + 1) + 1 = m at h5 abv_100
  rw [← hW, F.pow] at h5
  have h7 : n * (F.val (is_term_eval_section (S + T) y) / G) ≤ Real.log (2 ^ m) + Real.log ((α + β) ^ n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr

theorem exp_value_sum_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V → P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (is_term_eval_section (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (is_term_eval_section (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1 : T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2 : ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.exponential_evaluation_bound _ _ y hG h0 h1 h2

private theorem eval_section_eq_zero_of_map_eq_zero (T : (∀ v, X v) → ℚ) {y : V → P} (hg : F.g y = 0) : F.val (is_term_eval_section T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.section_val_empty T y
  have := F.exists_residue_specialization (BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover T id fun x _ => ⟨x, rfl⟩) y
  rw [F.exists_adjoin_coeffs_of_valuation_cover, hg, zero_mul] at this
  exact le_antisymm this (F.nonneg_of_invariant_approximation _)

theorem bound_of_disjoint_prime_supports {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (is_term_eval_section (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (is_term_eval_section (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs : 0 ≤ s := (F.nonneg_of_invariant_approximation _).trans (h i₀ hi₀)
  have h' : ∀ i, F.val (is_term_eval_section (T i) y) ≤ s := fun i => by
    by_cases hi : T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.g_nonneg_1 y).eq_or_lt with hg | hg
  · rw [F.eval_section_eq_zero_of_map_eq_zero _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.exp_value_sum_le univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s / F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith

theorem evaluation_sum_bound {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (is_term_eval_section (T i) y) ≤ s) :
    F.val (is_term_eval_section (deriv_eq_sum_of_weighted_sum T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := exists_tensor_sum_decomposition T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.g_nonneg_1 y) (Real.log_natCast_nonneg _))
  · exact F.bound_of_disjoint_prime_supports S y (fun i _ => (F.exists_residue_specialization (hres i).exists_residue_specialization y).trans (h i)) h0

theorem valuation_le_section {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (is_term_eval_section (T i) y) ≤ F.val (is_term_eval_section (deriv_eq_sum_of_weighted_sum T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.section_val_empty, F.section_val_empty]
  · exact F.exists_residue_specialization (tensor_comparison.tensor_comparison_component_sum T i).exists_residue_specialization y

theorem functional_bound_of_perturbation {x : IsCompatibleSplitIndex P} {N r : ℝ} (hN : x.has_real_bound N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.eval_section_le_log_card_sum x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr

theorem value_le_radius_mul_bound {x : IsCompatibleSplitIndex P} {N r : ℝ} (hN : x.has_real_bound N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.functional_bound_of_perturbation (x := is_term_eval_section x.T fun _ => p) hN x.y hr h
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
  have : f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, pullback_function_apply, this]
theorem dist_le_of_observable_family_close.exi_108 {O : GrowthScale} {F : MonotoneTensorFunctional P} (h : F.dist_le_of_observable_family_close O) (f : Q → P) : (F.exi_108 f).dist_le_of_observable_family_close O :=
  fun S T _ => h S T _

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

@[simp] theorem weighted_scale_apply (c : ℝ) (hc : 0 ≤ c) (x : IsCompatibleSplitIndex P) : (F.eval_weighted_homogeneous_scale c hc).val x = c * F.val x := rfl
@[simp] theorem scale_weight_apply (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.eval_weighted_homogeneous_scale c hc).g y = c * F.g y := mul_div_assoc ..
@[simp] theorem scaled_distance_eq (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.eval_weighted_homogeneous_scale c hc).d p q = c * F.d p q := F.scale_weight_apply ..
theorem dist_le_of_observable_family_close.eval_weighted_homogeneous_scale {O : GrowthScale} {F : MonotoneTensorFunctional P} (h : F.dist_le_of_observable_family_close O) (c : ℝ) (hc : 0 ≤ c) : (F.eval_weighted_homogeneous_scale c hc).dist_le_of_observable_family_close O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc

theorem analytic_bounds_of_eventually {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → MonotoneTensorFunctional P) (f : IsCompatibleSplitIndex P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : MonotoneTensorFunctional P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).dist_le_of_observable_family_close O) → F.dist_le_of_observable_family_close O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 adj_101 H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).number_field_polynomial_of_local_data T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 adj_101 H)

theorem exists_pointwise_approximation {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → MonotoneTensorFunctional P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : MonotoneTensorFunctional P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).dist_le_of_observable_family_close O) → F.dist_le_of_observable_family_close O := by
  choose b hb using h
  have bdd : ∀ x : IsCompatibleSplitIndex P, ∃ B, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).section_val_empty x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.compatible_split_index_weight, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).value_le_radius_mul_bound x.polynomial_weight_bounded (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim : ∀ x : IsCompatibleSplitIndex P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).nonneg_of_invariant_approximation x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := analytic_bounds_of_eventually G f hf
  exact ⟨F, hf, hF⟩

theorem tendsto_distance_of_pointwise {ι : Type*} {l : Filter ι} {G : ι → MonotoneTensorFunctional P} {F : MonotoneTensorFunctional P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _

open Classical in
noncomputable def weighted_polynomial_size (y : V → P) (G : ℝ) (T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (is_term_eval_section T.f y) / G)

private theorem size_eq_exp_normalized_value (y : V → P) (G : ℝ) {T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V} (hT : T.f ≠ 0) :
    F.weighted_polynomial_size y G T = Real.exp (F.val (is_term_eval_section T.f y) / G) := ite_eq_right hT

private theorem weighted_size_zero (y : V → P) (G : ℝ) {A : Type} [Fintype A] :
    F.weighted_polynomial_size y G (FiniteModularCombinatorics.first_factor_relation_of_product (0 : (V → A) → ℚ)) = 0 := ite_eq_left rfl

theorem weighted_size_germ_bound [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : FiniteModularCombinatorics.GermExpressionBound (F.weighted_polynomial_size y G) := by
  have nn : ∀ T, 0 ≤ F.weighted_polynomial_size y G T := fun T => by
    unfold weighted_polynomial_size; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le : ∀ T : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ V, F.weighted_polynomial_size y G T ≤ Real.exp (F.val (is_term_eval_section T.f y) / G) := fun T => by
    unfold weighted_polynomial_size; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.weighted_size_zero y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS : S.f = 0
    · rw [weighted_polynomial_size, ite_eq_left hS]; exact nn T
    · rw [F.size_eq_exp_normalized_value y G hS, F.size_eq_exp_normalized_value y G (BasedComparisonFamily.local_factor_congruence H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.exists_residue_specialization H y) h0.le)
  · by_cases hS : S = 0
    · rw [hS, zero_add, F.weighted_size_zero, zero_add]
    by_cases hT : T = 0
    · rw [hT, add_zero, F.weighted_size_zero, add_zero]
    rw [F.size_eq_exp_normalized_value y G (T := FiniteModularCombinatorics.first_factor_relation_of_product S) hS, F.size_eq_exp_normalized_value y G (T := FiniteModularCombinatorics.first_factor_relation_of_product T) hT]
    exact (le _).trans (F.exponential_evaluation_bound S T y hG h0 hS hT)
  · rw [F.size_eq_exp_normalized_value y G (T := 1) FieldValuedPoint.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a / G)) (F.val_100 y)).trans (by simp)
  · by_cases h : S.f = 0 ∨ T.f = 0
    · have : (S * T).f = 0 := funext fun z => by
        show S.f _ * T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [weighted_polynomial_size, ite_eq_left this]
      rcases h with h | h <;> simp [weighted_polynomial_size, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.size_eq_exp_normalized_value y G hS, F.size_eq_exp_normalized_value y G hT, F.size_eq_exp_normalized_value y G (T := S * T) (siegel_product_ne_zero hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl

theorem weighted_size_distance [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    FiniteModularCombinatorics.d (F.weighted_polynomial_size y G) u v = F.d (y u) (y v) / G := by
  have h : FiniteModularCombinatorics.exists_universal_support_polynomial ℚ Bool u v v = finite_product_integrality {u, v} := funext fun z => by
    simp [FiniteModularCombinatorics.exists_universal_support_polynomial, FiniteModularCombinatorics.indep_congr_1, FieldValuedPoint.product_pair_eq_indicator]
  rw [FiniteModularCombinatorics.d, FiniteModularCombinatorics.g, h, F.size_eq_exp_normalized_value y G (T := FiniteModularCombinatorics.first_factor_relation_of_product (finite_product_integrality {u, v})) (finite_assignment_bound _), Real.log_exp,
    F.pair_indicator_eq_if, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem pushforward_factor_comparison [Fintype P] [DecidableEq P] [Inhabited P] {φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ P → ℝ} (h : FiniteModularCombinatorics.GermExpressionBound φ) :
    ∃ F : MonotoneTensorFunctional P, ∀ x : IsCompatibleSplitIndex P, F.val x = Real.log (φ (FiniteModularCombinatorics.first_factor_relation_of_product (Ari_102.push x.y x.T))) := ⟨FieldValuedPoint.monotone_tensor_functional h, fun _ => rfl⟩

end MonotoneTensorFunctional

end Ari_102
