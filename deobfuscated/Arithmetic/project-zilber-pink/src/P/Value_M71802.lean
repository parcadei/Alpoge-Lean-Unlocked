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
variable {D X Λ C RationalMatrixFamilyBounds W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option RationalMatrixFamilyBounds)) (op : X → C → (Λ → W) → DifferentialHeightData)

def signed_perm (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma signed_perm_eval (k : D) (b : Bool) (o : X) : signed_perm π k b (valuation_bound_polynomial_eval π k b o) = o := by
  cases b <;> simp [signed_perm, valuation_bound_polynomial_eval]
lemma eval_signed_perm (k : D) (b : Bool) (v : X) : valuation_bound_polynomial_eval π k b (signed_perm π k b v) = v := by
  cases b <;> simp [signed_perm, valuation_bound_polynomial_eval]

def matrix_branch_choice (RationalMatrixFamilyBounds : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (RationalMatrixFamilyBounds ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, signed_perm π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def indexed_height_function (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → DifferentialHeightData :=
  if i.2.2 < t then fun w => algebraic_independent_of_adjoin_eq_top (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def encode_label (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (RationalMatrixFamilyBounds ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => matrix_branch_choice π RationalMatrixFamilyBounds v i (m i.1 (signed_perm π i.1 i.2.1 v))
def directional_height_data (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → DifferentialHeightData :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => indexed_height_function cl W i (m i.1 (signed_perm π i.1 i.2.1 v))

lemma exists_coordinate_index (v i) (t : D × X × Fin z) (b : Bool) : encode_label π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (valuation_bound_polynomial_eval π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [encode_label, matrix_branch_choice]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [eval_signed_perm, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [signed_perm_eval, h]

lemma label_absent_iff (t : D × X × Fin z) :
    (∀ b v i, encode_label π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, exists_coordinate_index, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma encode_label_dichotomy (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), encode_label π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, encode_label π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, exists_coordinate_index, h]

lemma exists_encode_left {o : RationalMatrixFamilyBounds} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), encode_label π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [encode_label, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [encode_label, matrix_branch_choice] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma card_signed_indices_le :
    ∑ v, o097893 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (signed_perm π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [count_prod_eq_sum]
  simp only [prime_index_count_eq_card, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (signed_perm π k true) (m k),
    Equiv.sum_comp (signed_perm π k false) (m k), two_mul]

private lemma signed_permutation_count_le {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (signed_perm π i.1 i.2.1 v)) :
    o097893 p ≤ ∑ v, o097893 (q v) + 2 * ∑ k, ∑ o, m k o :=
  (count_prod_eq_sum p).trans_le ((sum_le_sum fun v _ => (count_sum_type _).trans_le
    (add_le_add (bounded_lift_relation_mono (h1 v)) (bounded_lift_relation_mono (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (card_signed_indices_le π m) _))

lemma period_series_relation : o097893 (fun p : X × _ => encode_label (z := z) π m st p.1 p.2 ≠ none) +
    o097893 (fun p : X × _ => directional_height_data π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (o097893 (st v · ≠ none) + o097893 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (signed_permutation_count_le π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (signed_permutation_count_le π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [encode_label, directional_height_data, matrix_branch_choice, indexed_height_function, funext_iff])

lemma encoded_pair_count :
    o097893 (fun p : X × _ => ∃ t, encode_label (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (signed_permutation_count_le π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [encode_label, matrix_branch_choice])

variable [Fintype W] [Zero W]
lemma local_sq_error_cutoff_estimate (x : RationalMatrixFamilyBounds → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (encode_label π m st v i) (w i)) *
      ∏ c, directional_height_data π cl m op v c w =
      ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i) (w i)) * (∏ c, op v c w) *
        algebraic_independent_of_adjoin_eq_top (∀ k b (j : Fin z), j < m k (signed_perm π k b v) → w (cl k b j) = y (k, signed_perm π k b v, j)) := by
  simp only [sum_pi_sum_type_mul]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (encode_label π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (signed_perm π n.1 n.2.1 v) then y (n.1, signed_perm π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, IsSaturated_1 x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, encode_label, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [matrix_branch_choice]
      split_ifs <;> simp [IsSaturated_1]
    · rcases st v i with _ | _ | o <;> simp [IsSaturated_1]
  simp only [hS, ← indicator_mul_indicator, mul_assoc, sum_indicator_eq_mul, Fintype.prod_sum_type]
  simp only [directional_height_data, Sum.elim_inl, Sum.elim_inr, indexed_height_function, ite_apply, Pi.one_apply, ← prod_indicator_eq_indicator_forall,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma sum_assignment_indicator (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (algebraic_independent_of_adjoin_eq_top ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (signed_perm π k b v) → a v (cl k b j) = y (k, signed_perm π k b v, j)) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (∀ k o (j : Fin z), j < m k o →
        a (valuation_bound_polynomial_eval π k false o) (cl k false j) = a (valuation_bound_polynomial_eval π k true o) (cl k true j)) := by
  refine sum_indicator_eq_indicator (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (valuation_bound_polynomial_eval π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, signed_perm_eval, signed_perm_eval] <;> rwa [signed_perm_eval]
  · cases b <;> simp only [if_pos hj, eval_signed_perm, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, signed_perm_eval]
      rwa [signed_perm_eval]
    · exact h0 _ hj

lemma value_1 (x : RationalMatrixFamilyBounds → W) :
    ∑ a : X → Λ → W, (∏ v, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      algebraic_independent_of_adjoin_eq_top (∀ k o (j : Fin z), j < m k o →
        a (valuation_bound_polynomial_eval π k false o) (cl k false j) = a (valuation_bound_polynomial_eval π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      algebraic_independent_of_adjoin_eq_top (∀ t, (∀ b v i, encode_label π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 (Sum.elim x fun t => y t.1) (encode_label π m st v i) (w i)) *
        ∏ c, directional_height_data π cl m op v c w := by
  simp only [local_sq_error_cutoff_estimate, label_absent_iff, ← sum_pi_prod_eq_prod_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, prod_indicator_eq_indicator_forall]
  rw [← sum_assignment_indicator π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← indicator_mul_indicator]
  ring

end ArithmeticLevelConditions

lemma scaled_multiplicity_sum_le {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma Pol_101.bounded_labels_of_atlas {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : Pol_101 m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    bou_103 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    growth_le_of_power_bound (V₀ := Val.aeval_zero_of_universal_vanishing) c h2⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
