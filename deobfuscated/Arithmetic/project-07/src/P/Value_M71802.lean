module

public import P.SubspaceDivisorData_M61141

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace ArithmeticLevelConditions
variable {D X Λ C RationalMatrixFamilyBounds W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option RationalMatrixFamilyBounds)) (op : X → C → (Λ → W) → DifferentialHeightData)

def signed_perm (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma signed_perm_eval (k : D) (b : Bool) (o : X) : signed_perm π k b (valuation_bound_polynomial_eval π k b o) = o := by cases b <;> simp [signed_perm, valuation_bound_polynomial_eval]
lemma eval_signed_perm (k : D) (b : Bool) (v : X) : valuation_bound_polynomial_eval π k b (signed_perm π k b v) = v := by cases b <;> simp [signed_perm, valuation_bound_polynomial_eval]

def matrix_branch_choice (RationalMatrixFamilyBounds : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (RationalMatrixFamilyBounds ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, signed_perm π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def indexed_height_function (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → DifferentialHeightData :=
  if i.2.2 < t then fun w => algebraic_independent_of_adjoin_eq_top (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def encode_label (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (RationalMatrixFamilyBounds ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => matrix_branch_choice π RationalMatrixFamilyBounds v i (m i.1 (signed_perm π i.1 i.2.1 v))
def directional_height_data (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → DifferentialHeightData :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => indexed_height_function cl W i (m i.1 (signed_perm π i.1 i.2.1 v))

lemma exists_coordinate_index (v i) (t : D × X × Fin z) (b : Bool) : encode_label π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (valuation_bound_polynomial_eval π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [encode_label, matrix_branch_choice, signed_perm_eval, h]⟩
  rcases i with i | i
  · simp [encode_label] at h
  · simp only [encode_label, matrix_branch_choice, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [eval_signed_perm]⟩

lemma label_absent_iff (t : D × X × Fin z) :
    (∀ b v i, encode_label π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((exists_coordinate_index ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((exists_coordinate_index ..).1 e).1⟩

lemma encode_label_dichotomy (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), encode_label π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, encode_label π m st v i ≠ some (some (.inr (t, b))) := by
  rw [label_absent_iff]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (exists_coordinate_index ..).2 ⟨h, rfl⟩, fun p hp => ((exists_coordinate_index ..).1 hp).2⟩

lemma exists_encode_left {o : RationalMatrixFamilyBounds} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), encode_label π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [encode_label] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [encode_label] using hq)
    rfl
  · simp [encode_label, matrix_branch_choice] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma card_signed_indices_le : ∑ v, o097893 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (signed_perm π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [count_prod_eq_sum]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (signed_perm π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [prime_index_count_eq_card, Fin.card_filter_val_lt]; exact min_le_right ..

lemma period_series_relation : o097893 (fun p : X × _ => encode_label (z := z) π m st p.1 p.2 ≠ none) +
    o097893 (fun p : X × _ => directional_height_data π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := card_signed_indices_le (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)))).trans (by omega))
  simp only [count_prod_eq_sum (α := X), count_sum_type, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (bounded_lift_relation_mono (by simp [encode_label]))
    (bounded_lift_relation_mono fun j => mt fun e => ?_)) (add_le_add (bounded_lift_relation_mono (by simp [encode_label, matrix_branch_choice])) (bounded_lift_relation_mono fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [directional_height_data, Sum.elim_inl, e]
  rfl

lemma encoded_pair_count : o097893 (fun p : X × _ => ∃ t, encode_label (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (card_signed_indices_le (z := z) π m)
  simp only [count_prod_eq_sum (α := X), count_sum_type]
  exact sum_le_sum fun v _ => (add_le_add ((bounded_lift_relation_mono (by simp [encode_label])).trans_eq count_false_eq_zero) le_rfl).trans
    ((zero_add _).trans_le (bounded_lift_relation_mono (by simp +contextual [encode_label, matrix_branch_choice])))

variable [Fintype W] [Zero W]
lemma local_sq_error_cutoff_estimate (x : RationalMatrixFamilyBounds → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (encode_label π m st v i) (w i)) * ∏ c, directional_height_data π cl m op v c w =
      ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i) (w i)) * (∏ c, op v c w) *
        algebraic_independent_of_adjoin_eq_top (∀ k b (j : Fin z), j < m k (signed_perm π k b v) → w (cl k b j) = y (k, signed_perm π k b v, j)) := by
  have e1 : ∀ s w, IsSaturated_1 (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturated_1 x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, IsSaturated_1 (Sum.elim x fun t : _ × Bool => y t.1) (matrix_branch_choice π RationalMatrixFamilyBounds v i t) w ↔
      w = if i.2.2 < t then y (i.1, signed_perm π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold matrix_branch_choice
    split_ifs <;> rfl
  rw [sum_pi_sum_type_mul]
  refine sum_congr rfl fun w _ => ?_
  have spe_100 : ∀ (g : D × Bool × Fin z → W) (f : _ → DifferentialHeightData), ∑ u : _ → W, algebraic_independent_of_adjoin_eq_top (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_indicator_eq_mul]
  simp only [Sum.forall, encode_label, directional_height_data, Sum.elim_inl, Sum.elim_inr, e1, e2, ← indicator_mul_indicator, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, spe_100]
  refine congrArg _ (congrArg _ ?_)
  rw [indicator_congr (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (signed_perm π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, signed_perm π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_indicator_eq_indicator_forall]
  refine prod_congr rfl fun i _ => ?_
  unfold indexed_height_function
  split_ifs with e <;> simp [e]

lemma sum_assignment_indicator (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (algebraic_independent_of_adjoin_eq_top ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (signed_perm π k b v) → a v (cl k b j) = y (k, signed_perm π k b v, j)) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (∀ k o (j : Fin z), j < m k o → a (valuation_bound_polynomial_eval π k false o) (cl k false j) = a (valuation_bound_polynomial_eval π k true o) (cl k true j)) := by
  refine sum_indicator_eq_indicator (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (valuation_bound_polynomial_eval π k b o) k b j (by rwa [signed_perm_eval])
    rw [k, k, signed_perm_eval, signed_perm_eval]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [eval_signed_perm] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma value_1 (x : RationalMatrixFamilyBounds → W) :
    ∑ a : X → Λ → W, (∏ v, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      algebraic_independent_of_adjoin_eq_top (∀ k o (j : Fin z), j < m k o → a (valuation_bound_polynomial_eval π k false o) (cl k false j) = a (valuation_bound_polynomial_eval π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, algebraic_independent_of_adjoin_eq_top (∀ t, (∀ b v i, encode_label π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (encode_label π m st v i) (w i)) *
        ∏ c, directional_height_data π cl m op v c w := by
  simp only [local_sq_error_cutoff_estimate, label_absent_iff, ← sum_pi_prod_eq_prod_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_assignment_indicator, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => algebraic_independent_of_adjoin_eq_top _), prod_indicator_eq_indicator_forall, mul_left_comm, indicator_mul_indicator]

end ArithmeticLevelConditions

lemma scaled_multiplicity_sum_le {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have shifted_commutator_sandwich_eq_zero : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at shifted_commutator_sandwich_eq_zero
  exact_mod_cast shifted_commutator_sandwich_eq_zero

lemma Pol_101.bounded_labels_of_atlas {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : Pol_101 m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    bou_103 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @growth_le_of_power_bound Val.aeval_zero_of_universal_vanishing _ _ _ _ c h2⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
