import P.NumberFieldCoordinateConditions_M76127

namespace NumberFieldEmbeddings_1.Closed_1

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem Num_100.le (h : Num_100 H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem Num_100.iterate_le_size_add_mul (h : Num_100 H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class IterateUpperBound (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : Num_100 H → x ≤ H^[i] s

structure rooted_direction_relation (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : IterateUpperBound H s val i

attribute [instance] rooted_direction_relation.level

namespace IterateUpperBound

theorem hei_100 (h : IterateUpperBound H s x i) (o : i ≤ j) : IterateUpperBound H s x j := ⟨fun g => (h.le g).trans (g.iterate_le_size_add_mul o s)⟩

theorem exists_valuation_adapted_coordinates (h : x ≤ s) : IterateUpperBound H s x 0 := ⟨fun _ => h⟩

theorem con_101 [a : IterateUpperBound H s x i] [b : IterateUpperBound H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    IterateUpperBound H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.hei_100 (le_max_left i j)).le g) ((b.hei_100 (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem sq_le_self_pow (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [IterateUpperBound H s x i] [IterateUpperBound H s y j] : IterateUpperBound H s (no_index (x + y)) (max i j + 1) :=
  con_101 (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (sq_le_self_pow t)

instance mul [IterateUpperBound H s x i] [IterateUpperBound H s y j] : IterateUpperBound H s (x * y) (max i j + 1) :=
  con_101 fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (sq_le_self_pow t)

instance pow [IterateUpperBound H s x i] [IterateUpperBound H s y j] : IterateUpperBound H s (x ^ y) (max i j + 1) :=
  con_101 (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance counting_profile_condition_factorial [IterateUpperBound H s x i] : IterateUpperBound H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem iterate_bound_of_small_input (h : x ≤ 10 ^ 4) : IterateUpperBound H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((sq_le_self_pow s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : IterateUpperBound H s 0 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 1 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 2 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 3 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 4 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 5 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 8 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 9 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 10 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 16 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 32 2 := iterate_bound_of_small_input (by decide)
instance : IterateUpperBound H s 48 2 := iterate_bound_of_small_input (by decide)

instance pol_100 {f : ℕ → ℕ} [a : IterateUpperBound H s x i] [b : ∀ g : rooted_direction_relation H s i, IterateUpperBound H s (f g.val) j] :
    IterateUpperBound H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : IterateUpperBound H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance is_term_list_sum {f : ℕ → ℕ} [IterateUpperBound H s x i] [∀ g : rooted_direction_relation H s i, IterateUpperBound H s (f g.val) j] :
    IterateUpperBound H s ((List.range x).map f).sum (max i j + 1) := pol_100

theorem prime_condition_change_point (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → IterateUpperBound H s y j → IterateUpperBound H t y 0) → IterateUpperBound H t x c) :
    IterateUpperBound H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => exists_valuation_adapted_coordinates ((a.hei_100 o).le g)).le g⟩

variable [a : IterateUpperBound H s x i] [b : IterateUpperBound H s y j] [c : IterateUpperBound H s z k] [d : IterateUpperBound H s u l] [e : IterateUpperBound H s v m]
  [f : IterateUpperBound H s w n] {r q : ℕ}

variable (x)

include a in
theorem iterate_upper_bound_add (h : ∀ t [IterateUpperBound H t x 0], IterateUpperBound H t r q) : IterateUpperBound H s r (i + q) :=
  prime_condition_change_point q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [IterateUpperBound H t x 0] [IterateUpperBound H t y 0], IterateUpperBound H t r q) : IterateUpperBound H s r (max i j + q) :=
  prime_condition_change_point q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [IterateUpperBound H t x 0] [IterateUpperBound H t y 0] [IterateUpperBound H t z 0], IterateUpperBound H t r q) :
    IterateUpperBound H s r (max i (max j k) + q) :=
  prime_condition_change_point q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem iterate_upper_bound_of_four_bounds (h : ∀ t [IterateUpperBound H t x 0] [IterateUpperBound H t y 0] [IterateUpperBound H t z 0] [IterateUpperBound H t u 0], IterateUpperBound H t r q) :
    IterateUpperBound H s r (max i (max j (max k l)) + q) :=
  prime_condition_change_point q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem iterate_upper_bound_step (h : ∀ t [IterateUpperBound H t x 0] [IterateUpperBound H t y 0] [IterateUpperBound H t z 0] [IterateUpperBound H t u 0] [IterateUpperBound H t v 0], IterateUpperBound H t r q) :
    IterateUpperBound H s r (max i (max j (max k (max l m))) + q) := prime_condition_change_point q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem iterate_upper_bound_six_inputs (h : ∀ t [IterateUpperBound H t x 0] [IterateUpperBound H t y 0] [IterateUpperBound H t z 0] [IterateUpperBound H t u 0] [IterateUpperBound H t v 0] [IterateUpperBound H t w 0],
    IterateUpperBound H t r q) : IterateUpperBound H s r (max i (max j (max k (max l (max m n)))) + q) := prime_condition_change_point q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end IterateUpperBound

theorem IterateUpperBound.le_jump_of_two_iterate_bounds (g : Num_100 H) (h : IterateUpperBound H s x i) (o : IterateUpperBound H s i j) (p : j ≤ 99) : x ≤ jump_1 H s :=
  (h.le g).trans (g.iterate_le_size_add_mul ((o.hei_100 p).le g) s)

theorem Num_100.le_jump_of_two_iterate_bounds (g : Num_100 H) (b : ℕ) : H b ≤ jump_1 H b :=
  IterateUpperBound.le_jump_of_two_iterate_bounds (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem Num_100.jump_1 (g : Num_100 H) : Num_100 (jump_1 H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.iterate_le_size_add_mul (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.le_jump_of_two_iterate_bounds b)⟩

theorem IterateUpperBound.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class WeightedLevelRepresentation (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) IterateUpperBound.value_1 {C : ℕ → ℕ → ℕ} [h : WeightedLevelRepresentation H C] [IterateUpperBound H s x i] [IterateUpperBound H s y j] :
    IterateUpperBound H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((IterateUpperBound.add (x := x) (y := y)).le g))⟩

abbrev ArithmeticHypotheses (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := WeightedLevelRepresentation H fun k => NumberFieldPolynomials_6.bound (e k)

instance {e : ℕ → ℕ} [h : ArithmeticHypotheses H fun _ => e] [a : IterateUpperBound H s x i] : IterateUpperBound H s (NumberFieldPolynomials_6.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem sum_integer_tuple_lengths (b k : ℕ) : ((integer_tuple_list b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (integer_tuple_list b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ integer_tuple_list b k, l.length = k := by
    unfold integer_tuple_list
    induction k with
    | zero => simp
    | succ k o =>
      have e : (int_106.IntegralFieldRealization.computable_realization_comp b).length = 2 * b + 1 := by simp [int_106.IntegralFieldRealization.computable_realization_comp]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem WeightedLevelRepresentation.bound {e : ℕ → ℕ → ℕ} [WeightedLevelRepresentation H e] (g : Num_100 H) : ArithmeticHypotheses (jump_1 H) e :=
  ⟨fun k n => by
    have a : IterateUpperBound H (k + n) n 0 := .exists_valuation_adapted_coordinates le_add_self
    refine (IterateUpperBound.iterate (P := fun j b => IterateUpperBound H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).le_jump_of_two_iterate_bounds g
      inferInstance (by decide)
    have : IterateUpperBound H (k + n) k j := (IterateUpperBound.exists_valuation_adapted_coordinates le_self_add).hei_100 j.zero_le
    exact max_self j ▸ IterateUpperBound.lift₂ b k fun _ => by
      unfold NumberFieldPolynomials_6.con_101
      exact .hei_100 inferInstance (by decide)⟩

end NumberFieldEmbeddings_1.Closed_1
