import P.SkolemPositivityCriterion_M16422
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem encode_int_of_nat (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem encode_neg_succ (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem int_to_nat_eq_decode_parity (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · change m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · change 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem nat_abs_eq_half_succ_encode (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem encode_nat_cast_sub (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, encode_int_of_nat]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, encode_neg_succ]
    omega

private theorem primrec_int_to_nat {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (int_to_nat_eq_decode_parity (f a)).symm

private theorem primrec_int_nat_abs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (nat_abs_eq_half_succ_encode (f a)).symm

private theorem primrec_int_sub_nat_cast {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (encode_nat_cast_sub _ _).symm)

private theorem int_eq_to_nat_sub_remainder (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem primrec_int_add_1 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (primrec_int_sub_nat_cast
    (Primrec.nat_add.comp (primrec_int_to_nat hf) (primrec_int_to_nat hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (primrec_int_nat_abs hf) (primrec_int_to_nat hf))
      (Primrec.nat_sub.comp (primrec_int_nat_abs hg) (primrec_int_to_nat hg)))).of_eq fun a => ?_
  conv_rhs => rw [int_eq_to_nat_sub_remainder (f a), int_eq_to_nat_sub_remainder (g a)]
  push_cast
  ring

private theorem primrec_int_mul_1 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := primrec_int_to_nat hf
  have hpg := primrec_int_to_nat hg
  have exists_bounded_lattice_generators_1 := Primrec.nat_sub.comp (primrec_int_nat_abs hf) hpf
  have hng := Primrec.nat_sub.comp (primrec_int_nat_abs hg) hpg
  refine (primrec_int_sub_nat_cast
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp exists_bounded_lattice_generators_1 hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp exists_bounded_lattice_generators_1 hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [int_eq_to_nat_sub_remainder (f a), int_eq_to_nat_sub_remainder (g a)]
  push_cast
  ring

private theorem primrec_decide_nonneg {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => decide (0 ≤ f a) :=
  (Primrec.eq.decide.comp (primrec_int_nat_abs hf) (primrec_int_to_nat hf)).of_eq fun a =>
    decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

end Integers

section Lists

private theorem primrec_list_map_sum : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_int_add_1 (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private theorem sum_zip_with_mul_eq (a w : List ℤ) : (List.zipWith (· * ·) a w).sum =
    ((List.range a.length).map fun i => a.getI i * w.getI i).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x a ih =>
    cases w with
    | nil => simp [List.range_succ_eq_map, Function.comp_def]
    | cons y w => simp [List.range_succ_eq_map, ih w, Function.comp_def]

private theorem primrec_integer_dot_product :
    Primrec fun y : List ℤ × List ℤ => (List.zipWith (· * ·) y.1 y.2).sum :=
  (primrec_list_map_sum.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (primrec_int_mul_1 (Primrec.list_getI.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
    fun y => (sum_zip_with_mul_eq y.1 y.2).symm

private theorem primrec_recurrence_step :
    Primrec fun y : List ℤ × List ℤ => recurrenceStep_1 y.1 y.2 :=
  (Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp primrec_integer_dot_product (Primrec.const []))).of_eq fun _ => rfl

private theorem head_eq_head_default_zero (l : List ℤ) : l.headI = l.headD 0 := by
  cases l <;> rfl

theorem primrec_list_recurrence_1 :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => listRecurrence_1 x.1.1 x.1.2 x.2 :=
  (Primrec.list_headI.comp (Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
    (primrec_recurrence_step.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).to₂)).of_eq
    fun _ => head_eq_head_default_zero _

theorem primrec_list_pair_transform :
    Primrec fun p : List ℤ × List ℤ => recurrence_size p.1 p.2 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (primrec_int_nat_abs Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

def check_integer_interval (p : List ℤ × List ℤ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).foldr
    (fun m b => (decide (m < lo) || decide (0 ≤ listRecurrence_1 p.1 p.2 m)) && b) true

theorem primrec_list_pair_entry :
    Primrec fun x : (List ℤ × List ℤ) × (ℕ × ℕ) => check_integer_interval x.1 x.2.1 x.2.2 :=
  (Primrec.list_foldr
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const true)
    (Primrec.and.comp
      (Primrec.or.comp
        (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (primrec_decide_nonneg (primrec_list_recurrence_1.comp
          ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

theorem interval_check_iff_nonnegative (p : List ℤ × List ℤ) (lo hi : ℕ) :
    check_integer_interval p lo hi = true ↔ ∀ m, lo ≤ m → m ≤ hi → 0 ≤ listRecurrence_1 p.1 p.2 m := by
  have key : ∀ l : List ℕ, l.foldr
      (fun m b => (decide (m < lo) || decide (0 ≤ listRecurrence_1 p.1 p.2 m)) && b) true =
      true ↔ ∀ m ∈ l, lo ≤ m → 0 ≤ listRecurrence_1 p.1 p.2 m := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.foldr_cons, Bool.and_eq_true, ih, List.forall_mem_cons, Bool.or_eq_true,
        decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact ⟨fun h'' => absurd h'' (by omega), h'⟩
        · exact ⟨fun _ => h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        by_cases hy : y < lo
        · exact Or.inl hy
        · exact Or.inr (h (by omega))
  rw [check_integer_interval, key]
  simp only [List.mem_range]
  exact ⟨fun h m h1 h2 => h m (by omega) h1, fun h m h1 h2 => h m h2 (by omega)⟩

end Lists

section Window

variable (a init : List ℤ)

private theorem length_iterate_recurrence_step (hk : 0 < init.length) (m : ℕ) :
    ((recurrenceStep_1 a)^[m] init).length = init.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', recurrenceStep_1, List.length_append, List.length_tail, ih,
      List.length_singleton]
    omega

private theorem iterate_recurrence_get (hk : 0 < init.length) :
    ∀ i m, i < init.length →
      ((recurrenceStep_1 a)^[m] init).getI i = listRecurrence_1 a init (m + i) := by
  intro i
  induction i with
  | zero =>
    intro m _
    rw [add_zero, listRecurrence_1, ← head_eq_head_default_zero]
    cases (recurrenceStep_1 a)^[m] init <;> rfl
  | succ i ih =>
    intro m hi
    have hlen := length_iterate_recurrence_step a init hk m
    rw [show m + (i + 1) = m + 1 + i by omega, ← ih (m + 1) (by omega),
      Function.iterate_succ_apply', recurrenceStep_1]
    generalize (recurrenceStep_1 a)^[m] init = w at hlen ⊢
    cases w with
    | nil => simp at hlen; omega
    | cons x w =>
      simp only [List.length_cons] at hlen
      rw [List.tail_cons, List.getI_cons_succ, List.getI_append _ _ _ (by omega)]

private theorem get_append_singleton_length (d : ℤ) :
    ∀ l : List ℤ, (l ++ [d]).getI l.length = d := by
  intro l
  induction l <;> simp_all

private theorem list_range_sum_eq_finset_sum_3 (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem list_recurrence_is_linear (hlen : init.length = a.length) (hk : 0 < a.length) :
    IsLinearRecurrence_1 (fun i : Fin a.length => a.get i) (listRecurrence_1 a init) := by
  intro m
  have hk' : 0 < init.length := hlen ▸ hk
  have hw := length_iterate_recurrence_step a init hk' m
  rw [show m + a.length = m + 1 + (init.length - 1) by omega,
    ← iterate_recurrence_get a init hk' _ _ (by omega), Function.iterate_succ_apply',
    recurrenceStep_1]
  have ht : ((recurrenceStep_1 a)^[m] init).tail.length = init.length - 1 := by
    rw [List.length_tail, hw]
  rw [← ht, get_append_singleton_length, sum_zip_with_mul_eq, list_range_sum_eq_finset_sum_3, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getI_eq_getElem _ i.2, iterate_recurrence_get a init hk' _ _ (by omega)]
  rfl

private theorem list_recurrence_nil (m : ℕ) : listRecurrence_1 [] [] m = 0 := by
  have key : ∀ m, (recurrenceStep_1 [])^[m] [] = [] ∨ (recurrenceStep_1 [])^[m] [] = [0] := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, recurrenceStep_1]
  rcases key m with h | h <;> simp [listRecurrence_1, h]

private theorem abs_le_recurrence_bound {z : ℤ} (hz : z ∈ a ++ init) :
    |z| ≤ (recurrence_size a init : ℤ) := by
  have key : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih x hx)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast key _ _ (List.mem_map_of_mem hz)

end Window

theorem skolem_threshold_condition_holds : skolem_threshold_condition := by
  intro a init hs
  refine ⟨?_, hs.2, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos a.length with h | h
    · have ha : a = [] := List.length_eq_zero_iff.1 h
      have hi : init = [] := List.length_eq_zero_iff.1 (hs.1.trans h)
      subst ha hi
      intro m
      simp [list_recurrence_nil]
    · exact list_recurrence_is_linear a init hs.1 h
  · exact abs_le_recurrence_bound a init (List.mem_append_left _ (List.get_mem a i))
  · have hk : 0 < init.length := by have := hs.1; omega
    have hi' : i < init.length := by have := hs.1; omega
    have e := iterate_recurrence_get                a init hk i 0 hi'
    rw [Function.iterate_zero_apply, zero_add, List.getI_eq_getElem _ hi'] at e
    rw [← e]
    exact abs_le_recurrence_bound a init             (List.mem_append_right _ (List.getElem_mem hi'))

end w_arith.Roth_1.Positivity_1
