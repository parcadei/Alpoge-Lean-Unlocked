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
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [exists_common_exceptional_integer, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma offset_add_weight_le_next (h : Fintype.equivFin I i < Fintype.equivFin I i') : exists_common_exceptional_integer w i + w i ≤ exists_common_exceptional_integer w i' := by
  rw [offset_add_weight_eq_prefix_sum, exists_common_exceptional_integer]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma offset_add_weight_le_sum (w : I → ℕ) (i : I) : exists_common_exceptional_integer w i + w i ≤ ∑ i, w i := by
  rw [offset_add_weight_eq_prefix_sum]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma index_eq_of_offset_eq (hk : k < w i) (hk' : k' < w i') (h : exists_common_exceptional_integer w i + k = exists_common_exceptional_integer w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := offset_add_weight_le_next (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := offset_add_weight_le_next (w := w) h'; omega

lemma exists_block_offset (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ exists_common_exceptional_integer w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨exists_common_exceptional_integer w a.1 + a.2, by have := offset_add_weight_le_sum w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : exists_common_exceptional_integer w i + k = exists_common_exceptional_integer w i' + k' := congrArg Fin.val h
    obtain rfl := index_eq_of_offset_eq k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end h_arg_9697

variable {𝓦 : EtaleSubstitutionSystem} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def eventually_transfer_to_alg_closed_fields (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma transfer_apply_of_injective_slot {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : eventually_transfer_to_alg_closed_fields en sl θ v (p, sl a) = θ a p := by
  simp [eventually_transfer_to_alg_closed_fields, h, hi.extend_apply]

lemma sum_over_residual_assignments {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → DifferentialHeightData) : ∑ θ : S → P → 𝓦.W, Φ (eventually_transfer_to_alg_closed_fields en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, algebraic_independent_of_adjoin_eq_top (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        algebraic_independent_of_adjoin_eq_top (GradedFractionGenerators en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → eventually_transfer_to_alg_closed_fields en sl θ v s = 0 := by
    intro θ v s hs
    unfold eventually_transfer_to_alg_closed_fields
    split_ifs with wed_100
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨wed_100, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, GradedFractionGenerators en (fun _ => M) (eventually_transfer_to_alg_closed_fields en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [transfer_apply_of_injective_slot hi θ ⟨false, rfl⟩, transfer_apply_of_injective_slot hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (eventually_transfer_to_alg_closed_fields en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [transfer_apply_of_injective_slot hi θ ⟨false, rfl⟩, transfer_apply_of_injective_slot hi θ' ⟨false, rfl⟩] at this
  · by_contra eva_108
    have h1 := of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul eva_108))
    have h2 := of_indicator_ne_zero (right_ne_zero_of_mul eva_108)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [transfer_apply_of_injective_slot hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [indicator_eq_one_of_true (h0 θ), indicator_eq_one_of_true (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def slice_intersection_dimension_bound (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma slice_dimension_bounds {n : ℕ} (h : n < z) : (slice_intersection_dimension_bound z n : ℕ) = n := by
  simp [slice_intersection_dimension_bound, Nat.mod_eq_of_lt h]

def differential_height_of_vector (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → DifferentialHeightData) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : DifferentialHeightData :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, slice_intersection_dimension_bound z (o + q.2))) else 1

lemma etale_solution_extension (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → DifferentialHeightData} (hA : ∀ v, 𝓦.EtaleSolution _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.EtaleSolution (Λ ⊕ P × Fin z) (differential_height_of_vector eg A on o v) := by
  unfold differential_height_of_vector
  split_ifs
  · exact EtaleSubstitutionSystem.comp (hA v) _
  · exact 𝓦.algebraic_relation_of_cofinite_specializations 1 (.inr rfl)

lemma etale_solution_weight_bound (eg : V → E → P) (h_loc_3428 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → DifferentialHeightData) (hA : ∀ i v, 𝓦.EtaleSolution _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_loc_5860 : M ≤ z) :
    differential_height_operator_expansion (card V * (card P * M + o097893 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, exists_common_exceptional_integer wd i + wd i ≤ M := fun i => hM ▸ offset_add_weight_le_sum wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => slice_intersection_dimension_bound z (exists_common_exceptional_integer wd a.1.1 + a.2)
  have exists_bounded_automorphy_factor_1 : ∀ a, (sl a : ℕ) = exists_common_exceptional_integer wd a.1.1 + a.2 := fun a => slice_dimension_bounds (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [exists_bounded_automorphy_factor_1] at h
    obtain rfl : i = i' := Subtype.ext (index_eq_of_offset_eq (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [exists_bounded_automorphy_factor_1]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := exists_block_offset (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [exists_bounded_automorphy_factor_1]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => etale_solution_extension eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, o097893 (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [count_prod_eq_sum]
      calc _ ≤ ∑ p : P, o097893 (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => bounded_lift_relation_mono fun j h => h.2
        _ = card P * M := by simp [prime_index_count_eq_card, Fin.card_filter_val_lt, min_eq_right h_loc_5860]
    have ho : ∀ v, o097893 (fun i => differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v ≠ 1) ≤ o097893 on := fun v =>
      bounded_lift_relation_mono fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + o097893 on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v (Sum.elim (x v) (eventually_transfer_to_alg_closed_fields en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [differential_height_of_vector, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact transfer_apply_of_injective_slot hi θ (h_loc_3428 v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, algebraic_independent_of_adjoin_eq_top (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v (Sum.elim (x v) (y v))) *
              algebraic_independent_of_adjoin_eq_top (GradedFractionGenerators en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, Ari_102.PolynomialEliminationData.prod_indicator_eq_indicator_forall, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, differential_height_of_vector eg (A i) (on i) (exists_common_exceptional_integer wd i) v (Sum.elim (x v) (eventually_transfer_to_alg_closed_fields en sl θ v)) :=
          (sum_over_residual_assignments hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          sum_sigma_functions_prod_eq_prod_sum (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma differential_height_operator_expansion.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → DifferentialHeightData} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → DifferentialHeightData} (h : differential_height_operator_expansion N en n g cl lv op) (reduction_of_canonical_height_hypotheses : I → Prop) :
    differential_height_operator_expansion (N + card V * o097893 reduction_of_canonical_height_hypotheses) en n (fun x => algebraic_independent_of_adjoin_eq_top (∀ i, ¬ reduction_of_canonical_height_hypotheses i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => algebraic_independent_of_adjoin_eq_top (¬ reduction_of_canonical_height_hypotheses i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.algebraic_relation_of_cofinite_specializations (algebraic_independent_of_adjoin_eq_top (¬ reduction_of_canonical_height_hypotheses i)) ?_
      by_cases hb : reduction_of_canonical_height_hypotheses i <;> simp [algebraic_independent_of_adjoin_eq_top, hb]
  · dsimp only
    have hb : ∀ v, o097893 (fun c : C ⊕ I => c.elim (op v) (fun i _ => algebraic_independent_of_adjoin_eq_top (¬ reduction_of_canonical_height_hypotheses i)) ≠ 1) ≤
        o097893 (op v · ≠ 1) + o097893 reduction_of_canonical_height_hypotheses := fun v => by
      rw [count_sum_type]
      exact Nat.add_le_add_left (bounded_lift_relation_mono fun i hi => by_contra fun hb => hi (funext fun _ => by simp [algebraic_independent_of_adjoin_eq_top, hb])) _
    calc _ ≤ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1) + o097893 reduction_of_canonical_height_hypotheses) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      Ari_102.PolynomialEliminationData.prod_indicator_eq_indicator_forall, forall_const]
    ring

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
