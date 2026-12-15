import P.ExistsIterateCloseToConstant_M09754

namespace w_arith.SearchHeights_1

namespace REPredClosure

open Nat.Partrec (Code)
open Encodable

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem re_pred_of_exists_computable {P : α → Prop} {f : α × ℕ → Bool} (hf : Computable f)
    (H : ∀ a, P a ↔ ∃ k, f (a, k) = true) : REPred P := by
  have h : Partrec fun a => Nat.rfind fun k => Part.some (f (a, k)) :=
    Partrec.rfind (Computable₂.partrec₂ (f := fun a k => f (a, k)) hf)
  refine (Partrec.dom_re h).of_eq fun a => ?_
  rw [H]
  constructor
  · intro hd
    obtain ⟨k, hk, -⟩ := Nat.rfind_dom.1 hd
    exact ⟨k, (Part.mem_some_iff.1 hk).symm⟩
  · rintro ⟨k, hk⟩
    exact Nat.rfind_dom.2 ⟨k, Part.mem_some_iff.2 hk.symm, fun _ => trivial⟩

theorem exists_monotone_boolean_search {P : α → Prop} (hP : REPred P) : ∃ f : α × ℕ → Bool, Computable f ∧
    (∀ a k l, k ≤ l → f (a, k) = true → f (a, l) = true) ∧ ∀ a, P a ↔ ∃ k, f (a, k) = true := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hP
  refine ⟨fun p => (Code.evaln p.2 c (encode p.1)).isSome, ?_, ?_, ?_⟩
  · exact Primrec.option_isSome.to_comp.comp (Code.primrec_evaln.to_comp.comp
      (Computable.pair (Computable.pair .snd (.const c)) (Computable.encode.comp .fst)))
  · intro a k l exists_compatible_local_transform h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono exists_compatible_local_transform hx⟩
  · intro a
    have e : Code.eval c (encode a) = (Part.assert (P a) fun _ => Part.some ()).map encode := by
      rw [hc]; simp [encodek]
    constructor
    · intro h
      have : encode () ∈ Code.eval c (encode a) := by
        rw [e]; exact Part.mem_map _ (Part.mem_assert h (Part.mem_some ()))
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 this
      exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
      have h := Code.evaln_sound hx
      rw [e, Part.mem_map_iff] at h
      obtain ⟨_, h1, -⟩ := h
      exact (Part.mem_assert_iff.1 h1).1

omit [Primcodable β] in
theorem bool_rec_range (g : ℕ → Bool) (m : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun i s => g i && s) m = true ↔ ∀ i < m, g i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h2 i) (· ▸ h1),
      fun h => ⟨h m (Nat.lt_succ_self m), fun i hi => h i (hi.trans (Nat.lt_succ_self m))⟩⟩

omit [Primcodable β] in
theorem bool_rec_list (L : List β) (g : β → Bool) :
    Nat.rec (motive := fun _ => Bool) true (fun i s => (Option.casesOn L[i]? true g : Bool) && s)
      L.length = true ↔ ∀ b ∈ L, g b = true := by
  rw [bool_rec_range, List.forall_mem_iff_getElem]
  refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
  · simpa [List.getElem?_eq_getElem hi] using h hi
  · simpa [List.getElem?_eq_getElem hi] using h hi

omit [Primcodable β] in
theorem exists_common_number_field_extension {f : β → ℕ → Bool} (hf : ∀ b k l, k ≤ l → f b k = true → f b l = true) :
    ∀ L : List β, (∀ b ∈ L, ∃ k, f b k = true) → ∃ k, ∀ b ∈ L, f b k = true
  | [], _ => ⟨0, by simp⟩
  | b :: L, h => by
    obtain ⟨k₁, h₁⟩ := h b (List.mem_cons_self ..)
    obtain ⟨k₂, h₂⟩ := exists_common_number_field_extension hf L fun c hc => h c (List.mem_cons_of_mem _ hc)
    refine ⟨max k₁ k₂, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hf _ _ _ (le_max_left _ _) h₁, fun c hc => hf _ _ _ (le_max_right _ _) (h₂ c hc)⟩

theorem re_pred_comp_computable {P : β → Prop} {f : α → β} (hP : REPred P) (hf : Computable f) :
    REPred fun a => P (f a) := by
  obtain ⟨g, hg, -, H⟩ := exists_monotone_boolean_search hP
  exact re_pred_of_exists_computable (hg.comp (Computable.pair (hf.comp .fst) .snd)) fun a => H (f a)

theorem re_pred_and {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) : REPred fun a => P a ∧ Q a := by
  obtain ⟨f, hf, -, HP⟩ := exists_monotone_boolean_search hP
  obtain ⟨g, hg, -, cubic_relation_height_bound⟩ := exists_monotone_boolean_search hQ
  refine re_pred_of_exists_computable (f := fun p => f (p.1, p.2.unpair.1) && g (p.1, p.2.unpair.2))
    (Primrec.and.to_comp.comp (hf.comp (Computable.pair .fst (Computable.fst.comp
      (Computable.unpair.comp .snd)))) (hg.comp (Computable.pair .fst (Computable.snd.comp
      (Computable.unpair.comp .snd))))) fun a => ?_
  rw [HP, cubic_relation_height_bound]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    exact ⟨Nat.pair k l, by simp [Nat.unpair_pair, hk, hl]⟩
  · rintro ⟨k, hk⟩
    rw [Bool.and_eq_true] at hk
    exact ⟨⟨_, hk.1⟩, ⟨_, hk.2⟩⟩

theorem re_pred_or {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) : REPred fun a => P a ∨ Q a := by
  obtain ⟨f, hf, -, HP⟩ := exists_monotone_boolean_search hP
  obtain ⟨g, hg, -, cubic_relation_height_bound⟩ := exists_monotone_boolean_search hQ
  refine re_pred_of_exists_computable (f := fun p => f p || g p) (Primrec.or.to_comp.comp hf hg) fun a => ?_
  rw [HP, cubic_relation_height_bound]
  simp only [Bool.or_eq_true, exists_or]

theorem re_pred_exists_of_computable {P : α × β → Prop} (hP : REPred P) : REPred fun a => ∃ b, P (a, b) := by
  obtain ⟨f, hf, -, H⟩ := exists_monotone_boolean_search hP
  refine re_pred_of_exists_computable (f := fun p : α × ℕ => Option.casesOn (decode (α := β) p.2.unpair.1) false
      fun b => f ((p.1, b), p.2.unpair.2))
    (Computable.option_casesOn (f := fun _ => false) (g := fun p b => f ((p.1, b), p.2.unpair.2))
      (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp .snd))) (Computable.const false)
      (hf.comp (Computable.pair (Computable.pair (Computable.fst.comp .fst) .snd)
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp .fst))))).to₂) fun a => ?_
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (H _).1 hb
    exact ⟨Nat.pair (encode b) k, by simp [Nat.unpair_pair, encodek, hk]⟩
  · rintro ⟨k, hk⟩
    rcases h : decode (α := β) k.unpair.1 with _ | b
    · simp [h] at hk
    · simp only [h] at hk
      exact ⟨b, (H _).2 ⟨_, hk⟩⟩

theorem re_pred_list_forall {P : α × β → Prop} {l : α → List β} (hP : REPred P) (hl : Computable l) :
    REPred fun a => ∀ b ∈ l a, P (a, b) := by
  obtain ⟨f, hf, hm, H⟩ := exists_monotone_boolean_search hP
  refine re_pred_of_exists_computable (f := fun p : α × ℕ => Nat.rec (motive := fun _ => Bool) true
      (fun i s => (Option.casesOn (l p.1)[i]? true fun b => f ((p.1, b), p.2) : Bool) && s)
      (l p.1).length)
    (Computable.nat_rec (Computable.list_length.comp (hl.comp .fst)) (Computable.const true)
      (Primrec.and.to_comp.comp (Computable.option_casesOn (f := fun _ => true)
        (g := fun q b => f ((q.1.1, b), q.1.2)) (Computable.list_getElem?.comp
        (hl.comp (Computable.fst.comp .fst)) (Computable.fst.comp .snd)) (Computable.const true)
        (hf.comp (Computable.pair (Computable.pair (Computable.fst.comp (Computable.fst.comp .fst))
          .snd) (Computable.snd.comp (Computable.fst.comp .fst)))).to₂)
        (Computable.snd.comp .snd)).to₂) fun a => ?_
  simp only [bool_rec_list]
  constructor
  · intro h
    exact exists_common_number_field_extension (f := fun b k => f ((a, b), k)) (fun b k l => hm (a, b) k l) (l a)
      fun b hb => (H _).1 (h b hb)
  · rintro ⟨k, hk⟩ b hb
    exact (H _).2 ⟨k, hk b hb⟩

theorem re_pred_bounded_forall {P : α × ℕ → Prop} {n : α → ℕ} (hP : REPred P) (hn : Computable n) :
    REPred fun a => ∀ i < n a, P (a, i) :=
  (re_pred_list_forall hP (Primrec.list_range.to_comp.comp hn)).of_eq fun a => by simp [List.mem_range]

theorem exists_partrec_selector {P : α × β → Prop} (hP : REPred P) : ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom) := by
  obtain ⟨f, hf, -, H⟩ := exists_monotone_boolean_search hP
  let F : α → ℕ → Option β := fun a k => Option.casesOn (decode (α := β) k.unpair.1) none
    fun b => cond (f ((a, b), k.unpair.2)) (some b) none
  have hF : Computable₂ F :=
    (Computable.option_casesOn (f := fun _ => none)
      (g := fun p b => cond (f ((p.1, b), p.2.unpair.2)) (some b) none)
      (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp .snd))) (Computable.const none)
      (Computable.cond (hf.comp (Computable.pair (Computable.pair (Computable.fst.comp .fst) .snd)
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp .fst)))))
        (Computable.option_some.comp .snd) (Computable.const none)).to₂).to₂
  refine ⟨fun a => Nat.rfindOpt (F a), Partrec.rfindOpt hF, fun a => ⟨fun b hb => ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
    simp only [F] at hk
    rcases h : decode (α := β) k.unpair.1 with _ | c
    · simp [h] at hk
    · rcases e : f ((a, c), k.unpair.2) with _ | _
      · simp [h, e] at hk
      · simp only [h, e, Bool.cond_true, Option.mem_def, Option.some.injEq] at hk
        exact hk ▸ (H _).2 ⟨_, e⟩
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (H _).1 hb
    refine Nat.rfindOpt_dom.2 ⟨Nat.pair (encode b) k, b, ?_⟩
    simp [F, Nat.unpair_pair, encodek, hk]

theorem exists_computable_choice {P : α × β → Prop} (hP : REPred P) (h : ∀ a, ∃ b, P (a, b)) :
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a) := by
  obtain ⟨g, hg, H⟩ := exists_partrec_selector hP
  refine ⟨fun a => (g a).get ((H a).2 (h a)), hg.of_eq_tot fun a => Part.get_mem _,
    fun a => (H a).1 _ (Part.get_mem _)⟩

def differential_membership_iff (p : List β × ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]] (fun _ ws => p.1.flatMap fun b => ws.map (b :: ·)) p.2

theorem computable_differential_membership : Computable (differential_membership_iff (β := β)) :=
  (Primrec.nat_rec (f := fun _ : List β => [[]])
    (g := fun l (p : ℕ × List (List β)) => l.flatMap fun b => p.2.map (b :: ·)) (Primrec.const _)
    (Primrec.list_flatMap Primrec.fst (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to_comp

omit [Primcodable β] in
theorem mem_words_iff (l : List β) (n : ℕ) (w : List β) :
    w ∈ differential_membership_iff (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l := by
  induction n generalizing w with
  | zero => cases w <;> simp [differential_membership_iff]
  | succ n ih =>
    cases w with
    | nil => simp [differential_membership_iff]
    | cons c w =>
      have : c :: w ∈ differential_membership_iff (l, n + 1) ↔ c ∈ l ∧ w ∈ differential_membership_iff (l, n) := by
        simp [differential_membership_iff, List.mem_flatMap]
      rw [this, ih]
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      tauto

end REPredClosure

open REPredClosure in
theorem recursive_predicate_closure : REPredClosure where
  comp := re_pred_comp_computable
  and := re_pred_and
  or := re_pred_or
  ex := re_pred_exists_of_computable
  all := re_pred_list_forall
  primitive_recursive_bound_eq := re_pred_bounded_forall
  choice := exists_partrec_selector
  computable_witness_eq := exists_computable_choice
  lists_of_length_1 := ⟨differential_membership_iff, computable_differential_membership, fun l n w => mem_words_iff l n w⟩

end w_arith.SearchHeights_1
