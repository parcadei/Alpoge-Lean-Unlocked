module
public import P.NumberFieldCoordinateCondition_M82179
import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

open Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem encode_int_of_nat (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem encode_neg_succ (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem int_to_nat_eq_decode_parity (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · show m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · show 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem nat_abs_eq_half_succ_encode (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · show m = (2 * m + 1) / 2
    omega
  · show m + 1 = (2 * m + 1 + 1) / 2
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

private theorem primrec_int_cast {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a : ℤ) :=
  (primrec_int_sub_nat_cast hf (Primrec.const 0)).of_eq fun a => by simp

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

end Integers

section Search

variable {α : Type} [Primcodable α]

private theorem primrec_fin_sum {M : Type} [AddCommMonoid M] [Primcodable M]
    (log_height_add_le_of_finrank_le : Primrec fun p : M × M => p.1 + p.2) :
    ∀ {n : ℕ} {f : α → Fin n → M}, (∀ i, Primrec fun a => f a i) → Primrec fun a => ∑ i, f a i
  | 0, f, _ => by simpa using (Primrec.const (0 : M) : Primrec fun _ : α => (0 : M))
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact log_height_add_le_of_finrank_le.comp ((hf 0).pair (primrec_fin_sum log_height_add_le_of_finrank_le fun i => hf i.succ))

private theorem primrec_forall_fin :
    ∀ {n : ℕ} {P : α → Fin n → Prop}, (∀ i, PrimrecPred fun a => P a i) →
      PrimrecPred fun a => ∀ i, P a i
  | 0, P, _ => (Primrec.primrecPred (p := fun _ : α => True) (by simpa using
      (Primrec.const true : Primrec fun _ : α => true))).of_eq fun a => by simp
  | n + 1, P, hP => ((hP 0).and (primrec_forall_fin fun i => hP i.succ)).of_eq fun _ =>
      Fin.forall_fin_succ.symm

private theorem primrec_fin_apply {σ : Type} [Primcodable σ] {n : ℕ} {f : α → Fin n → σ}
    (hf : Primrec f) (i : Fin n) : Primrec fun a => f a i :=
  Primrec.fin_app.comp hf (Primrec.const i)

private theorem primrec_pred_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ => ¬ p % m = 0 ∨ m = 1 :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not).or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq fun p => ?_
  rw [Nat.prime_def_lt]
  exact and_congr_right fun _ => forall₂_congr fun m _ => by
    rw [Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
    exact Iff.rfl

private abbrev search_parameters (s L D : ℕ) :=
  (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) × (Fin L → ℤ)

variable {s L D : ℕ}

private def finite_index_code (x : search_parameters s L D) : ℕ :=
  ∑ i, x.1 i + ∑ r, ∑ i, (x.2.1 r i).natAbs + ∑ r, ∑ d, (x.2.2.1 r d).natAbs +
    ∑ r, (x.2.2.2 r).natAbs

private def exponent_vector_2 (N k : ℕ) : Fin s → ℕ := fun i => k / (N + 1) ^ (i : ℕ) % (N + 1)

private def integer_coefficient_vector (N k : ℕ) : Fin D → ℤ :=
  fun d => ((k / (2 * N + 1) ^ (d : ℕ) % (2 * N + 1) : ℕ) : ℤ) - N

private def search_candidate (y : search_parameters s L D × ℕ) : Prop :=
  (∀ i, (y.1.1 i).Prime) ∧ ∃ k ∈ List.range ((y.2 + 1) ^ s),
    ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
      mixed_linear_system y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (exponent_vector_2 y.2 k) (integer_coefficient_vector y.2 k')

private theorem primrec_finite_index_code : Primrec (finite_index_code (s := s) (L := L) (D := D)) := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 + p.2 := Primrec.nat_add
  have h1 : Primrec fun x : search_parameters s L D => x.1 := Primrec.fst
  have h2 : Primrec fun x : search_parameters s L D => x.2.1 := Primrec.fst.comp Primrec.snd
  have h3 : Primrec fun x : search_parameters s L D => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec fun x : search_parameters s L D => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (primrec_fin_sum hn fun i => primrec_fin_apply h1 i)
    (primrec_fin_sum hn fun r => primrec_fin_sum hn fun i =>
      primrec_int_nat_abs (primrec_fin_apply (primrec_fin_apply h2 r) i)))
    (primrec_fin_sum hn fun r => primrec_fin_sum hn fun d =>
      primrec_int_nat_abs (primrec_fin_apply (primrec_fin_apply h3 r) d)))
    (primrec_fin_sum hn fun r => primrec_int_nat_abs (primrec_fin_apply h4 r))

private theorem primrec_encoded_relation :
    PrimrecRel fun (k' : ℕ) (y : (search_parameters s L D × ℕ) × ℕ) =>
      mixed_linear_system y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (exponent_vector_2 y.1.2 y.2)
        (integer_coefficient_vector y.1.2 k') := by
  have hz : Primrec fun p : ℤ × ℤ => p.1 + p.2 := primrec_int_add_1 Primrec.fst Primrec.snd
  have hx : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.1.1 :=
    Primrec.fst.comp hx
  have hC : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hx)
  have hC' : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have hb : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hbase : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => p.2.1.2 + 1 :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have h_loc_2107 : Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) => 2 * p.2.1.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 1)
  have he : ∀ i : Fin s, Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) =>
      exponent_vector_2 (s := s) p.2.1.2 p.2.2 i := fun i =>
    Primrec.nat_mod.comp (Primrec.nat_div.comp hk (ten_101.comp hbase (Primrec.const (i : ℕ))))
      hbase
  have hw : ∀ d : Fin D, Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) =>
      integer_coefficient_vector (D := D) p.2.1.2 p.1 d := fun d =>
    primrec_int_sub_nat_cast (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (ten_101.comp h_loc_2107 (Primrec.const (d : ℕ)))) h_loc_2107) hN
  have ht : ∀ (r : Fin L) (i : Fin s), Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) =>
      p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ exponent_vector_2 (s := s) p.2.1.2 p.2.2 i := fun r i =>
    (primrec_int_mul_1 (primrec_fin_apply (primrec_fin_apply hC r) i)
      (primrec_int_cast (ten_101.comp (primrec_fin_apply hq i) (he i)))).of_eq fun _ => by
        rw [Nat.cast_pow]
  have ht' : ∀ (r : Fin L) (d : Fin D), Primrec fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) =>
      p.2.1.1.2.2.1 r d * integer_coefficient_vector (D := D) p.2.1.2 p.1 d := fun r d =>
    primrec_int_mul_1 (primrec_fin_apply (primrec_fin_apply hC' r) d) (hw d)
  have height_bihomogeneous_le : ∀ r : Fin L, PrimrecPred fun p : ℕ × ((search_parameters s L D × ℕ) × ℕ) =>
      ∑ i, p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ exponent_vector_2 (s := s) p.2.1.2 p.2.2 i +
        ∑ d, p.2.1.1.2.2.1 r d * integer_coefficient_vector (D := D) p.2.1.2 p.1 d = p.2.1.1.2.2.2 r := fun r =>
    Primrec.eq.comp (primrec_int_add_1 (primrec_fin_sum hz (ht r)) (primrec_fin_sum hz (ht' r)))
      (primrec_fin_apply hb r)
  exact (primrec_forall_fin height_bihomogeneous_le).of_eq fun _ => Iff.rfl

private theorem primrec_prime_list_predicate :
    PrimrecPred (search_candidate (s := s) (L := L) (D := D)) := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : PrimrecPred fun y : (search_parameters s L D × ℕ) × ℕ =>
      ∃ k' ∈ List.range ((2 * y.1.2 + 1) ^ D),
        mixed_linear_system y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (exponent_vector_2 y.1.2 y.2)
          (integer_coefficient_vector y.1.2 k') :=
    primrec_encoded_relation.exists_mem_list.comp (Primrec.list_range.comp (ten_101.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) (Primrec.const D))) Primrec.id
  have h2 : PrimrecRel fun (k : ℕ) (y : search_parameters s L D × ℕ) =>
      ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
        mixed_linear_system y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (exponent_vector_2 y.2 k) (integer_coefficient_vector y.2 k') :=
    h1.comp (Primrec.snd.pair Primrec.fst)
  have h3 := h2.exists_mem_list.comp (Primrec.list_range.comp (ten_101.comp
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const s))) Primrec.id
  have h4 : PrimrecPred fun y : search_parameters s L D × ℕ => ∀ i, (y.1.1 i).Prime :=
    primrec_forall_fin fun i =>
      primrec_pred_prime.comp (primrec_fin_apply (Primrec.fst.comp Primrec.fst) i)
  exact (h4.and h3).of_eq fun _ => Iff.rfl


private theorem entries_le_finite_index_code (x : search_parameters s L D) :
    (∀ i, x.1 i ≤ finite_index_code x) ∧ (∀ r i, |x.2.1 r i| ≤ finite_index_code x) ∧
      (∀ r d, |x.2.2.1 r d| ≤ finite_index_code x) ∧ ∀ r, |x.2.2.2 r| ≤ finite_index_code x := by
  have h1 : ∀ i, x.1 i ≤ ∑ i, x.1 i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∀ r i, (x.2.1 r i).natAbs ≤ ∑ r, ∑ i, (x.2.1 r i).natAbs := fun r i =>
    (Finset.single_le_sum (f := fun i => (x.2.1 r i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun r => ∑ i, (x.2.1 r i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h3 : ∀ r d, (x.2.2.1 r d).natAbs ≤ ∑ r, ∑ d, (x.2.2.1 r d).natAbs := fun r d =>
    (Finset.single_le_sum (f := fun d => (x.2.2.1 r d).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ d)).trans (Finset.single_le_sum (f := fun r => ∑ d, (x.2.2.1 r d).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h4 : ∀ r, (x.2.2.2 r).natAbs ≤ ∑ r, (x.2.2.2 r).natAbs := fun r =>
    Finset.single_le_sum (f := fun r => (x.2.2.2 r).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  unfold finite_index_code
  refine ⟨fun i => ?_, fun r i => ?_, fun r d => ?_, fun r => ?_⟩
  · have := h1 i
    omega
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h2 r i).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h3 r d).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h4 r).trans (by omega)

private theorem prime_system_solution_criterion {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : mixed_system_small_solution_bound B)
    (x : search_parameters s L D) :
    search_candidate (x, B s L D (finite_index_code x)) ↔ (∀ i, (x.1 i).Prime) ∧
      ∃ (n : Fin s → ℕ) (z : Fin D → ℤ), mixed_linear_system x.1 x.2.1 x.2.2.1 x.2.2.2 n z := by
  refine and_congr_right fun hq => ⟨?_, ?_⟩
  · rintro ⟨k, -, k', -, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨n, z, h⟩
    obtain ⟨hs1, det_eq_weight_two_minor, h_le_7763, h_le_1065⟩ := entries_le_finite_index_code x
    obtain ⟨n', z', h', hn', hz'⟩ := hB s L D (finite_index_code x) x.1 x.2.1 x.2.2.1 x.2.2.2 hq hs1 det_eq_weight_two_minor
      h_le_7763 h_le_1065 n z h
    set N := B s L D (finite_index_code x)
    let f : Fin s → Fin (N + 1) := fun i => ⟨n' i, Nat.lt_succ_of_le (hn' i)⟩
    let g : Fin D → Fin (2 * N + 1) := fun d => ⟨(z' d + N).toNat, by
      have := abs_le.1 (hz' d)
      omega⟩
    refine ⟨finFunctionFinEquiv f, List.mem_range.2 (finFunctionFinEquiv f).isLt,
      finFunctionFinEquiv g, List.mem_range.2 (finFunctionFinEquiv g).isLt, ?_⟩
    have e1 : exponent_vector_2 N (finFunctionFinEquiv f) = n' := funext fun i => by
      rw [exponent_vector_2, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
    have e2 : integer_coefficient_vector N (finFunctionFinEquiv g) = z' := funext fun d => by
      rw [integer_coefficient_vector, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
      have := abs_le.1 (hz' d)
      show (((z' d + N).toNat : ℕ) : ℤ) - N = z' d
      omega
    rw [e1, e2]
    exact h'

theorem computable_prime_system_bound : number_field_sampling_condition := by
  intro B hB h_loc_18716 s L D
  have hN : Computable fun x : search_parameters s L D => B (s, L, D, finite_index_code x) :=
    hB.comp ((Computable.const s).pair ((Computable.const L).pair
      ((Computable.const D).pair primrec_finite_index_code.to_comp)))
  have hcomp : ComputablePred fun x : search_parameters s L D =>
      search_candidate (x, B (s, L, D, finite_index_code x)) := by
    obtain ⟨inst, h_mem_1416⟩ := primrec_prime_list_predicate (s := s) (L := L) (D := D)
    exact ⟨fun x => inst _, h_mem_1416.to_comp.comp (Computable.id.pair hN)⟩
  exact hcomp.of_eq fun x => prime_system_solution_criterion (B := fun s L D H => B (s, L, D, H)) h_loc_18716 x

end Search

end w_arith.Roth_1.Subspace_1
