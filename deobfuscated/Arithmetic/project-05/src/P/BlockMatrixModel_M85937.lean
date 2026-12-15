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

theorem padic_embedding_bound_prod_iff {R : indexed_event_family κ E Ω} {S : Finset (real_matrix_index E)} (ho : .inl false ∈ S) (i : κ) (p : real_matrix_index E)
    (a b : Ω × M) : exists_padic_embedding_norm_ge (product_event_family R S M) i p a b ↔ exists_padic_embedding_norm_ge R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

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
  have h_mem_1036 (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [derivation_minor_term, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : exists_padic_embedding_norm_ge R i' p = exists_padic_embedding_norm_ge R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, h_mem_1036]

theorem derivation_minor_term_injective (R : indexed_event_family κ E Ω) : Function.Injective (C.derivation_minor_term R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.common_index_compatibility R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.common_index_compatibility R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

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
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem relation_witness_row_le_add [Nonempty Ω] (R : indexed_event_family κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.relation_witness_row R β ≤ C.relation_witness_row R β' + c := by
  refine RootedDirectionSystem.val_le_add_of_weight_le _ _ (C.exists_nonzero_operator_coefficient R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem relation_witness_row_le [Nonempty Ω'] {R' : indexed_event_family κ E Ω'} {R : indexed_event_family κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.relation_witness_row R' β ≤ C.relation_witness_row R β := by
  refine RootedDirectionSystem.valuation_aeval_le (N := C.operator_family_lipschitz_bound R) (N' := C.operator_family_lipschitz_bound R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.exists_nonzero_operator_coefficient R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.common_index_compatibility R ..).1 hp
      refine (C.common_index_compatibility R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.common_index_compatibility R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem relation_row_invariant_under_equivalence [Nonempty Ω'] {R' : indexed_event_family κ E Ω'} {R : indexed_event_family κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.relation_witness_row R' β = C.relation_witness_row R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.relation_witness_row_le e e.injective (fun q a b => (h q a b).1) β)
    (C.relation_witness_row_le e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem witness_bound_add_log_card [Nonempty Ω] [Fintype M] [Nonempty M] (R : indexed_event_family κ E Ω) {S : Finset (real_matrix_index E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.relation_witness_row (product_event_family R S M) β = C.relation_witness_row R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := RootedDirectionSystem.value_eq_log_card_correction (N := C.operator_family_lipschitz_bound R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.exists_nonzero_operator_coefficient R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine RootedDirectionSystem.transfer_of_surjective_reindexing (N := (C.operator_family_lipschitz_bound R).cat Sum.isLeft ho m₀) (N' := C.operator_family_lipschitz_bound (product_event_family R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.exists_nonzero_operator_coefficient _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.common_index_compatibility R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.common_index_compatibility (product_event_family R S M) ..).symm))
        rw [padic_embedding_bound_prod_iff ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [RootedDirectionSystem.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (RootedDirectionSystem.val_le_add_of_weight_le _ _ (C.exists_nonzero_operator_coefficient R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [operator_family_lipschitz_bound, wt, derivation_minor_term, exists_common_coordinate_indexing]

theorem event_family_product_extension [Nonempty Ω] (R : indexed_event_family κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (real_matrix_index E)) (ho : ∀ k, .inl false ∈ S k) {R' : indexed_event_family κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, optional_matrix_index p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.relation_witness_row R' β = C.relation_witness_row R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.relation_row_invariant_under_equivalence (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.relation_row_invariant_under_equivalence (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (product_event_family R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, product_relation_iff_1, Fin.forall_fin_succ, and_assoc]),
      C.witness_bound_add_log_card R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end BlockMatrixModel
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
