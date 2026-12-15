module

public import P.SubspaceDivisorData_M61141

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteFamilies_5

section h_arg_9697
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def exists_common_exceptional_integer (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma offset_add_weight_eq_prefix_sum (w : I → ℕ) (i : I) :
    exists_common_exceptional_integer w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, exists_common_exceptional_integer, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma offset_add_weight_le_next (h : Fintype.equivFin I i < Fintype.equivFin I i') : exists_common_exceptional_integer w i + w i ≤ exists_common_exceptional_integer w i' := by
  rw [offset_add_weight_eq_prefix_sum, exists_common_exceptional_integer]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma offset_add_weight_le_sum (w : I → ℕ) (i : I) : exists_common_exceptional_integer w i + w i ≤ ∑ i, w i := by
  rw [offset_add_weight_eq_prefix_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma index_eq_of_offset_eq (hk : k < w i) (hk' : k' < w i') (h : exists_common_exceptional_integer w i + k = exists_common_exceptional_integer w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := offset_add_weight_le_next (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := offset_add_weight_le_next (w := w) e; omega

lemma exists_block_offset (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ exists_common_exceptional_integer w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨exists_common_exceptional_integer w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (offset_add_weight_le_sum w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : exists_common_exceptional_integer w i + k = exists_common_exceptional_integer w i' + k' := congrArg Fin.val h
    obtain rfl := index_eq_of_offset_eq k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end h_arg_9697

variable {𝓦 : EtaleSubstitutionSystem} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def eventually_transfer_to_alg_closed_fields (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma transfer_apply_of_injective_slot {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : eventually_transfer_to_alg_closed_fields en sl θ v (p, sl a) = θ a p := by
  simp only [eventually_transfer_to_alg_closed_fields, ite_eq_left h, hi.extend_apply]

lemma sum_over_residual_assignments {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → DifferentialHeightData) : ∑ θ : S → P → 𝓦.W, Φ (eventually_transfer_to_alg_closed_fields en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, algebraic_independent_of_adjoin_eq_top (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        algebraic_independent_of_adjoin_eq_top (GradedFractionGenerators en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (eventually_transfer_to_alg_closed_fields (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← transfer_apply_of_injective_slot (en := en) hi θ ⟨true, rfl⟩, h, transfer_apply_of_injective_slot hi θ' ⟨true, rfl⟩]
  · by_contra eva_108
    have evr_100 := of_indicator_ne_zero (right_ne_zero_of_mul eva_108)
    have blm_100 := of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul eva_108))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [transfer_apply_of_injective_slot hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(evr_100 p _ hQ.2).symm, rfl]
    · rw [blm_100 v (p, s) hQ, eventually_transfer_to_alg_closed_fields]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [indicator_eq_one_of_true, indicator_eq_one_of_true, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [transfer_apply_of_injective_slot hi _ ⟨false, rfl⟩, transfer_apply_of_injective_slot hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [eventually_transfer_to_alg_closed_fields]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def slice_intersection_dimension_bound (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma slice_dimension_bounds {n : ℕ} (h : n < z) : (slice_intersection_dimension_bound z n : ℕ) = n := Nat.mod_eq_of_lt h

def differential_height_of_vector (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → DifferentialHeightData) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : DifferentialHeightData :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, slice_intersection_dimension_bound z (o + q.2))) else 1

lemma etale_solution_extension (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → DifferentialHeightData} (hA : ∀ v, 𝓦.EtaleSolution _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.EtaleSolution (Λ ⊕ P × Fin z) (differential_height_of_vector eg A on o v) := by
  unfold differential_height_of_vector
  by_cases h : on
  · simpa only [h, ite_true] using EtaleSubstitutionSystem.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.algebraic_relation_of_cofinite_specializations 1 (.inr rfl)

lemma etale_solution_weight_bound (eg : V → E → P) (h_loc_3428 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → DifferentialHeightData) (hA : ∀ i v, 𝓦.EtaleSolution _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_loc_5860 : M ≤ z) :
    differential_height_operator_expansion (card V * (card P * M + o097893 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v := by
  refine ⟨fun v i => etale_solution_extension eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (bounded_lift_relation_mono fun i hi => ?_), fun x => ?_⟩
  · rw [count_prod_eq_sum]
    refine sum_le_card_nsmul _ _ _ fun p _ => (bounded_lift_relation_mono fun s h => h.2).trans ?_
    simp [prime_index_count_eq_card, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => slice_intersection_dimension_bound z (exists_common_exceptional_integer wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have h_loc_13129 : ∀ a : Σ i : {i // on i}, Fin (m i), exists_common_exceptional_integer wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ offset_add_weight_le_sum wd a.1)
  have val : ∀ a, (sl a : ℕ) = exists_common_exceptional_integer wd a.1 + a.2 := fun a => slice_dimension_bounds ((h_loc_13129 a).trans_le h_loc_5860)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (index_eq_of_offset_eq (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ h_loc_13129 a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := exists_block_offset (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_indicator_eq_indicator_forall, id]
  rw [← sum_over_residual_assignments hi hr fun y => ∏ v, ∏ i, differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → DifferentialHeightData, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, differential_height_of_vector, ← sum_sigma_functions_prod_eq_prod_sum]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (transfer_apply_of_injective_slot hi θ (h_loc_3428 v e) ⟨i, k⟩).symm

lemma differential_height_operator_expansion.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → DifferentialHeightData} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → DifferentialHeightData} (h : differential_height_operator_expansion N en n g cl lv op) (reduction_of_canonical_height_hypotheses : I → Prop) :
    differential_height_operator_expansion (N + card V * o097893 reduction_of_canonical_height_hypotheses) en n (fun x => algebraic_independent_of_adjoin_eq_top (∀ i, ¬ reduction_of_canonical_height_hypotheses i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => algebraic_independent_of_adjoin_eq_top (¬ reduction_of_canonical_height_hypotheses i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.algebraic_relation_of_cofinite_specializations _ (by by_cases h : reduction_of_canonical_height_hypotheses i; exacts [.inl (indicator_eq_zero_of_not (not_not.2 h)), .inr (indicator_eq_one_of_true h)])
  · simp only [count_sum_type, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => bounded_lift_relation_mono fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => indicator_eq_one_of_true h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_indicator_eq_indicator_forall,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
