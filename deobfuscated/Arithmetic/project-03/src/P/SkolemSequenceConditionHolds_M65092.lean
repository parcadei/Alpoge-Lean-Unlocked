module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

open Encodable

private lemma encode_int_equiv_nat_sum_nat (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma primrec_int_equiv_nat_sum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (encode_int_equiv_nat_sum_nat z).symm)

private lemma primrec_int_equiv_symm :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← encode_int_equiv_nat_sum_nat, Equiv.apply_symm_apply])

private def integer_pair_encoding (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def decode_integer_pair (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma primrec_nat_encoding : Primrec integer_pair_encoding := by
  refine (Primrec.sumCasesOn primrec_int_equiv_nat_sum
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma primrec_integer_map : Primrec decode_integer_pair := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (primrec_int_equiv_symm.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (primrec_int_equiv_symm.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [decode_integer_pair]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrec_nat_encoding.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrec_nat_encoding.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_integer_map.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [decode_integer_pair, integer_pair_encoding]
  push_cast
  linear_combination hz + hw

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrec_nat_encoding.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrec_nat_encoding.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_integer_map.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [decode_integer_pair, integer_pair_encoding]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma primrec_int_list_sum : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def integer_list_pairing (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def integer_recurrence_step_1 (c w : List ℤ) : List ℤ := w.tail ++ [integer_list_pairing c w]

private def integer_recurrence_step (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def recurrence_term (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((integer_recurrence_step_1 c)^[k] (integer_recurrence_step c u0)).getD 0 0

private lemma recurrence_dot_of_fn (c : List ℤ) (s : Fin c.length → ℤ) :
    integer_list_pairing c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, integer_list_pairing]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma of_fn_rec_step (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (recStep_1 c.length (fun i => c.get i) s) = integer_recurrence_step_1 c (List.ofFn s) := by
  simp only [integer_recurrence_step_1]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, recStep_1]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [recurrence_dot_of_fn]

private lemma iterate_rec_step_of_fn (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (integer_recurrence_step_1 c)^[k] (List.ofFn s) =
      List.ofFn ((recStep_1 c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      of_fn_rec_step c hN]

private lemma iterate_empty_rec_step (k : ℕ) :
    (integer_recurrence_step_1 [])^[k] [] = [] ∨ (integer_recurrence_step_1 [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma list_recurrence_eq_seq (c u0 : List ℤ) (k : ℕ) :
    recurrence_term c u0 k = recSeqList_1 c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : integer_recurrence_step [] u0 = [] := rfl
    rw [recurrence_term, this, recSeqList_1, recSeq_1]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases iterate_empty_rec_step k with h' | h' <;> rw [h'] <;> rfl
  · have h_loc_8421 : integer_recurrence_step c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [integer_recurrence_step])
      intro j h1 h2
      simp [integer_recurrence_step]
    rw [recurrence_term, h_loc_8421, iterate_rec_step_of_fn c hN, recSeqList_1, recSeq_1]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma primrec_recurrence_dot : Primrec₂ integer_list_pairing := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have h_loc_5629 : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    primrec_int_mul.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact primrec_int_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hN) h_loc_5629)

private lemma primrec_recurrence_step_1 : Primrec₂ integer_recurrence_step_1 :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) primrec_recurrence_dot

private lemma primrec_list_aux : Primrec₂ integer_recurrence_step :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrec_list_recurrence :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => recurrence_term q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (primrec_list_aux.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (primrec_recurrence_step_1.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem skolem_sequence_condition_holds : skolem_sequence_condition :=
  (primrec_list_recurrence.of_eq fun q => list_recurrence_eq_seq q.1.1 q.1.2 q.2).to_comp

end w_arith.Roth_1.Subspace_1
