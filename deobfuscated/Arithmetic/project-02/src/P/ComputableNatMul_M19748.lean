import Mathlib.Computability.Partrec
import P.ContDiffClmApplyOfContDiff_M27631

namespace ExplicitBounds_1.ArithmeticBounds.IntegerArithmetic_1

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_comp {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst_1 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_comp_primrec_pair {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ_1 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_range : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_factorial_2 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_comp_primrec_pair Primrec.nat_mul (computable_succ_1
      (computable_fst_1 Computable.snd)) (computable_snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_pointwise_add_2 : Computable fun a => f a + g a :=
  computable_comp_primrec_pair Primrec.nat_add hf hg

@[fun_prop] theorem computable_nat_sub_1 : Computable fun a => f a - g a :=
  computable_comp_primrec_pair Primrec.nat_sub hf hg

@[fun_prop] theorem computable_mul_3 : Computable fun a => f a * g a :=
  computable_comp_primrec_pair Primrec.nat_mul hf hg

@[fun_prop] theorem computable_pointwise_pow : Computable fun a => f a ^ g a :=
  computable_comp_primrec_pair (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_iterate_1 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_cons {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_length : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_reverse : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_foldl_1 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst_1 Computable.snd))
      (computable_snd Computable.snd)
      (hh.comp ((computable_fst_1 Computable.fst).pair
        ((computable_snd (computable_snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_list_foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_foldl_1 (computable_reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd Computable.snd).pair
      (computable_fst_1 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_list_map_2 {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_list_foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_cons (computable_snd Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst_1 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_list_sum {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_list_foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ExplicitBounds_1.ArithmeticBounds.IntegerArithmetic_1

section

namespace ExplicitBounds_1.ArithmeticBounds.IntegerIndex

open Encodable
variable {α : Type*} [Primcodable α]

theorem encode_int_nat_cast (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem encode_neg_succ (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem primrec_int_nat_cast : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (encode_int_nat_cast n).symm)

theorem primrec_int_neg_succ_1 : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (encode_neg_succ n).symm)

theorem primrec_int_sub_nat_cast_2 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (primrec_int_nat_cast.comp (Primrec.nat_sub.comp hf hg))
      (primrec_int_neg_succ_1.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem primrec_integer_coefficient_list_1 : Primrec integer_coefficient_list :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (primrec_int_sub_nat_cast_2 Primrec.snd Primrec.fst))

end ExplicitBounds_1.ArithmeticBounds.IntegerIndex

namespace ExplicitBounds_1.ArithmeticBounds.IntegerDegree

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id_1 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_polynomial_const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_parameter_family {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd_1 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_binary_comp_1 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_range_1 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_integer_coefficients : Computable fun a => IntegerIndex.integer_coefficient_list (f a) :=
  IntegerIndex.primrec_integer_coefficient_list_1.to_comp.comp hf

@[fun_prop] theorem computable_factorial_1 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_binary_comp_1 Primrec.nat_mul (computable_succ (computable_fst Computable.snd))
      (computable_snd_1 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_nat_add_3 : Computable fun a => f a + g a :=
  computable_binary_comp_1 Primrec.nat_add hf hg

@[fun_prop] theorem com_126 : Computable fun a => f a * g a :=
  computable_binary_comp_1 Primrec.nat_mul hf hg

@[fun_prop] theorem computable_polynomial_part_pow : Computable fun a => f a ^ g a :=
  computable_binary_comp_1 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_parametric_iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd_1 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_list_cons {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_list_append (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computable_list_length : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_list_reverse : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_list_foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst Computable.snd))
      (computable_snd_1 Computable.snd)
      (hh.comp ((computable_fst Computable.fst).pair
        ((computable_snd_1 (computable_snd_1 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_list_length hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_list_foldl (computable_list_reverse hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd_1 Computable.snd).pair
      (computable_fst Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_list_map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_list_cons (computable_snd_1 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_flat_map_1 {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computable_foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_list_append (hh.comp (Computable.fst.pair (computable_fst Computable.snd)))
      (computable_snd_1 Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_list_sum_1 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ExplicitBounds_1.ArithmeticBounds.IntegerDegree

namespace ExplicitBounds_1.ArithmeticBounds.IntegerIndex

open WithZero Module

theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end ExplicitBounds_1.ArithmeticBounds.IntegerIndex

end
