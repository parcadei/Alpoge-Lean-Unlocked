module

public import P.ExistsRingModelOfProductIndependence_M40072
public import P.TendstoCenteredValueLog_M53265

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev indexed_event_family (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def optional_matrix_index : Option (κ × E) → real_matrix_index E
  | none => .inl true
  | some q => .inr q.2

def exists_padic_embedding_norm_ge (R : indexed_event_family κ E Ω) (i : κ) : real_matrix_index E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def exists_common_coordinate_indexing (r : ρ) (i : κ) : real_matrix_index E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def product_event_family (R : indexed_event_family κ E Ω) (S : Finset (real_matrix_index E)) (M : Type) : indexed_event_family κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (optional_matrix_index q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem product_relation_iff_1 {R : indexed_event_family κ E Ω} {S : Finset (real_matrix_index E)} {q} {a b : Ω × M} :
    product_event_family R S M q a b ↔ R q a.1 b.1 ∧ (optional_matrix_index q ∈ S → a.2 = b.2) := Iff.rfl

theorem padic_embedding_bound_prod_iff {R : indexed_event_family κ E Ω} {S : Finset (real_matrix_index E)} (ho : .inl false ∈ S) (i : κ)
    (p : real_matrix_index E) (a b : Ω × M) :
    exists_padic_embedding_norm_ge (product_event_family R S M) i p a b ↔ exists_padic_embedding_norm_ge R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure BlockMatrixModel (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : BoundedTensorFunctional (real_matrix_index E)
  v : Matrix ρ κ ℤ
  P : RootedDirectionSystem (real_matrix_index E)
  auxiliary_coordinate_polynomial : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace BlockMatrixModel
variable (C : BlockMatrixModel ρ κ E)

def derivation_minor_term (R : indexed_event_family κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → real_matrix_index E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (exists_common_coordinate_indexing r i p, {ω' | exists_padic_embedding_norm_ge R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem common_index_compatibility (R : indexed_event_family κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : real_matrix_index E) :
    C.derivation_minor_term R (.inl (r, i, ω)) p = C.derivation_minor_term R (.inl (r', i', ω')) p ↔
      exists_common_coordinate_indexing r i p = exists_common_coordinate_indexing r' i' p ∧ exists_padic_embedding_norm_ge R i p ω ω' := by
  simp only [derivation_minor_term, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : exists_padic_embedding_norm_ge R i' p = exists_padic_embedding_norm_ge R i p := by rcases p with (_ | _) | _ <;> simp_all [exists_padic_embedding_norm_ge, exists_common_coordinate_indexing]
  rw [hs]
  set s := exists_padic_embedding_norm_ge R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem derivation_minor_term_injective (R : indexed_event_family κ E Ω) : Function.Injective (C.derivation_minor_term R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.common_index_compatibility R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.common_index_compatibility R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def operator_family_lipschitz_bound (R : indexed_event_family κ E Ω) : RootedDirectionSystem (real_matrix_index E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.derivation_minor_term R
  inj := C.derivation_minor_term_injective R

def wt (R : indexed_event_family κ E Ω) (β : κ → ℝ) : (C.operator_family_lipschitz_bound R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.auxiliary_coordinate_polynomial

def relation_witness_row (R : indexed_event_family κ E Ω) (β : κ → ℝ) : ℝ := (C.operator_family_lipschitz_bound R).val C.φ (.inl false) (C.wt R β)

theorem exists_nonzero_operator_coefficient [Nonempty Ω] (R : indexed_event_family κ E Ω) : ∃ u, (C.operator_family_lipschitz_bound R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [operator_family_lipschitz_bound]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem relation_witness_row_le_add [Nonempty Ω] (R : indexed_event_family κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.relation_witness_row R β ≤ C.relation_witness_row R β' + c := by
  refine RootedDirectionSystem.val_le_add_of_weight_le _ _ (C.exists_nonzero_operator_coefficient R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem relation_witness_row_le [Nonempty Ω'] {R' : indexed_event_family κ E Ω'} {R : indexed_event_family κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.relation_witness_row R' β ≤ C.relation_witness_row R β := by
  have hs : ∀ i p a b, exists_padic_embedding_norm_ge R i p (e a) (e b) → exists_padic_embedding_norm_ge R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine RootedDirectionSystem.valuation_aeval_le (N := C.operator_family_lipschitz_bound R) (N' := C.operator_family_lipschitz_bound R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.exists_nonzero_operator_coefficient R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v wed_100
    · exact (C.common_index_compatibility R' r r' i i' a b v).2
        (((C.common_index_compatibility R r r' i i' (e a) (e b) v).1 wed_100).imp_right (hs _ _ _ _))
    all_goals simp_all [operator_family_lipschitz_bound, derivation_minor_term]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.common_index_compatibility R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem relation_row_invariant_under_equivalence [Nonempty Ω'] {R' : indexed_event_family κ E Ω'} {R : indexed_event_family κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.relation_witness_row R' β = C.relation_witness_row R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.relation_witness_row_le e e.injective (fun q a b => (h q a b).1) β)
    (C.relation_witness_row_le e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem witness_bound_add_log_card [Nonempty Ω] [Fintype M] [Nonempty M] (R : indexed_event_family κ E Ω) {S : Finset (real_matrix_index E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.relation_witness_row (product_event_family R S M) β = C.relation_witness_row R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.relation_witness_row (product_event_family R S M) β =
      ((C.operator_family_lipschitz_bound R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    RootedDirectionSystem.transfer_of_surjective_reindexing _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.exists_nonzero_operator_coefficient _)
      (by rintro (_ | _) <;> rfl)
  have h2 := RootedDirectionSystem.value_eq_log_card_correction (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.exists_nonzero_operator_coefficient R) (C.wt R β)
  rw [h1, h2]
  unfold relation_witness_row
  refine le_antisymm ?_ ?_ <;>
    refine (RootedDirectionSystem.val_le_add_of_weight_le (c := 0) _ _ (C.exists_nonzero_operator_coefficient R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [operator_family_lipschitz_bound, wt, derivation_minor_term, exists_common_coordinate_indexing]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [operator_family_lipschitz_bound, derivation_minor_term])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [RootedDirectionSystem.cat, operator_family_lipschitz_bound, Sum.elim_inl, Prod.mk.injEq]
      rw [common_index_compatibility, common_index_compatibility, padic_embedding_bound_prod_iff ho]
      by_cases wed_100 : v ∈ S <;> simp [wed_100, and_assoc]
    all_goals simp [RootedDirectionSystem.cat, operator_family_lipschitz_bound, derivation_minor_term]

theorem event_family_product_extension [Nonempty Ω] (R : indexed_event_family κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (real_matrix_index E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : indexed_event_family κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, optional_matrix_index p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.relation_witness_row R' β = C.relation_witness_row R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.relation_row_invariant_under_equivalence (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.relation_row_invariant_under_equivalence e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (product_event_family R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      witness_bound_add_log_card _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, product_relation_iff_1, Fin.forall_fin_succ, and_assoc]

end BlockMatrixModel
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
