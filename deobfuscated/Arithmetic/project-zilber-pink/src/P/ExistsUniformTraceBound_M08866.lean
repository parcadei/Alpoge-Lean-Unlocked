import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PolynomialMethods.T
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def complex_scalar_tuple_condition [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure BoundedCoefficientFamily where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class Sized_1 (α : Type*) where
  WeightedIrreducibilityBounds : α → BoundedCoefficientFamily
def WeightedIrreducibilityBounds {α : Type*} [Sized_1 α] (x : α) : BoundedCoefficientFamily := Sized_1.WeightedIrreducibilityBounds x
def BoundedCoefficientFamily.eve_100 (S T : BoundedCoefficientFamily) : BoundedCoefficientFamily := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def BoundedCoefficientFamily.top : BoundedCoefficientFamily := ⟨fun _ => True, fun _ _ => trivial⟩
def BoundedCoefficientFamily.all {ι : Sort*} (T : ι → BoundedCoefficientFamily) : BoundedCoefficientFamily := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def BoundedCoefficientFamily.reindex_bounded_family (p : ℕ → Prop) : BoundedCoefficientFamily := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class GeneratedFunctionAlgebra (S T : BoundedCoefficientFamily) : Prop where
  le : ∀ R, S.p R → T.p R
class SamePowerClasses (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : SamePowerClasses a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class NatBoundIndex (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : NatBoundIndex j := ⟨⟩
instance (i j : ℕ) [NatBoundIndex i] [NatBoundIndex j] : NatBoundIndex (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [NatBoundIndex j] [NatBoundIndex k] [h : SamePowerClasses (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class RootCorootAxioms (j m : ℕ) : Prop where
  le : j ≤ m
class prime_transform_condition (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [NatBoundIndex j] : NatBoundIndex (Nat.mul n j) := ⟨⟩
instance : RootCorootAxioms j j := ⟨le_rfl⟩
instance [h : SamePowerClasses (Nat.ble j m) true] : RootCorootAxioms j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : RootCorootAxioms j m] : RootCorootAxioms j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : RootCorootAxioms j m] : RootCorootAxioms j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : prime_transform_condition i m c] [y : prime_transform_condition j m d] : prime_transform_condition (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : prime_transform_condition j m c] : prime_transform_condition (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : RootCorootAxioms j m] : prime_transform_condition j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [NatBoundIndex j] [x : prime_transform_condition j m c] [h : SamePowerClasses (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev arithmetic_function_family_of_intertwining (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance GeneratedFunctionAlgebra.self {S : BoundedCoefficientFamily} : GeneratedFunctionAlgebra S S := ⟨fun _ => id⟩
instance GeneratedFunctionAlgebra.exists_level_three_translate {S T U : BoundedCoefficientFamily} [x : GeneratedFunctionAlgebra S T] : GeneratedFunctionAlgebra (S.eve_100 U) T := ⟨fun R s => x.le R s.1⟩
instance GeneratedFunctionAlgebra.snd {S T U : BoundedCoefficientFamily} [x : GeneratedFunctionAlgebra S T] : GeneratedFunctionAlgebra (U.eve_100 S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class EtaleSolution (S T : BoundedCoefficientFamily) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (complex_scalar_tuple_condition k R)
class has_normalized_inverse_data (S T : BoundedCoefficientFamily) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (complex_scalar_tuple_condition k R)
inductive determinant_product_equations {β : Type*} (S : BoundedCoefficientFamily) (k : ℕ) (F : β → BoundedCoefficientFamily) (P : β → Prop) : Prop
  | intro (c : β) [b : EtaleSolution S (F c) k] (h : P c)

variable {S T U V : BoundedCoefficientFamily} {i j k a b R R' : ℕ} {α β : Type*}
theorem iterate_add_2 (i j R : ℕ) : complex_scalar_tuple_condition (i + j) R = complex_scalar_tuple_condition i (complex_scalar_tuple_condition j R) := Function.iterate_add_apply _ _ _ _
theorem le_expanded_bound_of_level_le (k R : ℕ) : R ≤ complex_scalar_tuple_condition k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem valuation_bound_mono_3 (h : j ≤ k) (h' : R ≤ R') : complex_scalar_tuple_condition j R ≤ complex_scalar_tuple_condition k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (iterate_add_2 d j R' ▸ le_expanded_bound_of_level_le d _)
theorem exi_138 (M : ℕ) : (M + 2) ^ (M + 2) ≤ complex_scalar_tuple_condition 1 M ∧ 250 ≤ complex_scalar_tuple_condition 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem has_normalized_inverse_data.eval_inclusion_eq_comp_map (h : ∀ R, T.p R → U.p R) [x : has_normalized_inverse_data S T i] : has_normalized_inverse_data S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem has_normalized_inverse_data.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : has_normalized_inverse_data S T i] : has_normalized_inverse_data S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((exi_138 _).1.trans_eq (iterate_add_2 1 i R).symm)⟩
instance (priority := 50) EtaleSolution.reindex_bounded_family [SamePowerClasses (Nat.ble k k) true] [x : has_normalized_inverse_data S T j] [Le j k] : EtaleSolution S T k := ⟨fun R s => T.mono (x.le R s) (valuation_bound_mono_3 Le.le le_rfl)⟩
instance (priority := 100) has_normalized_inverse_data.measure_singleton_eq_zero [x : EtaleSolution U T i] [y : has_normalized_inverse_data S U j] : has_normalized_inverse_data S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (iterate_add_2 i j R).ge⟩
instance (priority := 2000) has_normalized_inverse_data.self [x : GeneratedFunctionAlgebra S T] : has_normalized_inverse_data S T 0 := ⟨x.le⟩
instance has_normalized_inverse_data.top : has_normalized_inverse_data S .top 0 := ⟨fun _ _ => trivial⟩
instance has_normalized_inverse_data.eve_100 [x : has_normalized_inverse_data S T i] [y : has_normalized_inverse_data S U j] : has_normalized_inverse_data S (T.eve_100 U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (valuation_bound_mono_3 (i.le_add_right j) le_rfl), U.mono (y.le R s) (valuation_bound_mono_3 (j.le_add_left i) le_rfl)⟩⟩
theorem has_normalized_inverse_data.valuation_sum_mul_le_1 (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [has_normalized_inverse_data S T i] [has_normalized_inverse_data S U j] : has_normalized_inverse_data S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.eve_100 U) fun R s => h R s.1 s.2
theorem EtaleSolution.mono (x : EtaleSolution S T j) (h : j ≤ k) : EtaleSolution S T k := ⟨fun R s => T.mono (x.le R s) (valuation_bound_mono_3 h le_rfl)⟩
instance (priority := 40) EtaleSolution.exists_complex_lattice_realization [SamePowerClasses (Nat.ble a a) true] [x : has_normalized_inverse_data S T j] [Le j (Nat.mul a k)] : EtaleSolution S T (Nat.mul a k) :=
  EtaleSolution.mono ⟨x.le⟩ Le.le
class Ext (S U T V : BoundedCoefficientFamily) : Prop where
  norm_sq_mul_pow_le_sum_of_squares : ∀ {i}, has_normalized_inverse_data S U i → has_normalized_inverse_data T V i
instance : Ext S U S U := ⟨id⟩
instance {W : BoundedCoefficientFamily} [e : Ext S U T V] : Ext S U (W.eve_100 T) (W.eve_100 V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (le_expanded_bound_of_level_le _ R), (e.norm_sq_mul_pow_le_sum_of_squares x).le R s.2⟩⟩⟩

namespace determinant_product_equations
variable {F : β → BoundedCoefficientFamily} {P Q : β → Prop}
theorem ex (h : determinant_product_equations S k F P) : ∃ c, EtaleSolution S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem padic_complex_valuation_partial_deriv (h : determinant_product_equations S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : determinant_product_equations S k F P) (f : ∀ c, P c → [EtaleSolution S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem projective_point_condition_mono (h : determinant_product_equations T i F P) (f : ∀ c, P c → Q c) [has_normalized_inverse_data S T j] [Le (Nat.add i j) k] : determinant_product_equations S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := EtaleSolution.mono ⟨(has_normalized_inverse_data.measure_singleton_eq_zero (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : determinant_product_equations S j F P) [Le j k] : determinant_product_equations S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := EtaleSolution.mono (j := j) inferInstance Le.le) h
theorem lift (h : determinant_product_equations V j F P) (x : has_normalized_inverse_data S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : determinant_product_equations T k F P := have := e.norm_sq_mul_pow_le_sum_of_squares x; h.projective_point_condition_mono fun _ h => h
theorem imp' (h : determinant_product_equations S k F P) (f : ∀ c, P c → [EtaleSolution S (F c) k] → Q c) : determinant_product_equations S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : determinant_product_equations S k F P) : β := h.ex.choose
theorem chosen_determinant_solution_spec (h : determinant_product_equations S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : determinant_product_equations T i F P) : EtaleSolution T (F h.choose) i := h.ex.choose_spec.1
theorem reindex_bounded_family (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (complex_scalar_tuple_condition k R) ∧ P c) : determinant_product_equations S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (valuation_bound_mono_3 le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem differential_elimination_bound (h : determinant_product_equations S k F P) (s : S.p R) : ∃ c, (F c).p (complex_scalar_tuple_condition k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end determinant_product_equations
end

variable {S T U V : BoundedCoefficientFamily} {i j k a b R R' : ℕ} {α β : Type*}
instance : Sized_1 ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : Sized_1 ℤ := ⟨fun a => WeightedIrreducibilityBounds a.natAbs⟩
instance : Sized_1 ℚ := ⟨fun a => (WeightedIrreducibilityBounds a.num).eve_100 (WeightedIrreducibilityBounds a.den)⟩
instance : Sized_1 ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : Sized_1 (Fin n) := ⟨fun _ => .top⟩
instance [Sized_1 β] : Sized_1 (α → β) := ⟨fun f => .all fun i => WeightedIrreducibilityBounds (f i)⟩
instance {α' : Type*} [Sized_1 β] : Sized_1 (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => WeightedIrreducibilityBounds (f i j)⟩
instance [Sized_1 α] [Sized_1 β] : Sized_1 (α × β) := ⟨fun x => (WeightedIrreducibilityBounds x.1).eve_100 (WeightedIrreducibilityBounds x.2)⟩
instance [Sized_1 α] : Sized_1 (Finset α) := ⟨fun s => (WeightedIrreducibilityBounds s.card).eve_100 (.all fun x : s => WeightedIrreducibilityBounds x.1)⟩
def Moc_103 (x : ℝ) : BoundedCoefficientFamily := WeightedIrreducibilityBounds x⁻¹
theorem exists_uniform_valuation_bound_of_is_algebraic (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem add_two_pow_le_pow (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def Inv_100 (s : Finset α) (f : α → ℕ) : BoundedCoefficientFamily := (WeightedIrreducibilityBounds s.card).eve_100 (.all fun x : s => WeightedIrreducibilityBounds (f x))
variable [Sc]
namespace has_normalized_inverse_data
instance (priority := 1500) bounded_projection_nat_cast [h : SamePowerClasses (Nat.ble a (Nat.pow 2 250)) true] : has_normalized_inverse_data S (WeightedIrreducibilityBounds a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (add_two_pow_le_pow (a := 2) (by omega) (exi_138 R).2)).trans ((exi_138 _).1.trans_eq (iterate_add_2 1 1 R).symm)⟩
section
variable [has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i]
instance resolution_step_of_smooth : has_normalized_inverse_data S (WeightedIrreducibilityBounds a.succ) (Nat.add 1 i) := up (T := WeightedIrreducibilityBounds a) fun R h => (Nat.succ_le_succ h).trans (exists_uniform_valuation_bound_of_is_algebraic R).2.2
instance fg_adjoin_and_is_transcendence_basis : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a - b)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun _ h => (Nat.sub_le a b).trans h
instance hol_100 : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a / b)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun _ h => (Nat.div_le_self a b).trans h
instance factorial_mem_prime_of_log_norm_bound : has_normalized_inverse_data S (WeightedIrreducibilityBounds a.factorial) (Nat.add 1 i) := up (T := WeightedIrreducibilityBounds a) fun _ h => (Nat.factorial_le_pow a).trans (add_two_pow_le_pow (le_add_right h) h)
instance bound_choose : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a.choose b)) (Nat.add 1 i) := up (T := WeightedIrreducibilityBounds a) fun _ h => (Nat.choose_le_two_pow a b).trans (add_two_pow_le_pow (by omega) h)
instance exists_lie_preimage_of_mem_lie_span : has_normalized_inverse_data S (WeightedIrreducibilityBounds (range a)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance exists_least_finite_coeff_set : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card (Fin a))) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun _ h => (Fintype.card_fin a).trans_le h
instance local_parameter : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a : ℤ)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun _ h => h
instance exists_nonzero_twisted_power_sum : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a : ℝ)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance partial_derivative_relations [a.AtLeastTwo] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (no_index (OfNat.ofNat a : ℝ))) i := exists_nonzero_twisted_power_sum
variable [has_normalized_inverse_data S (WeightedIrreducibilityBounds b) j]
instance add : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a + b)) (Nat.add 1 (Nat.add i j)) := valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds a) (U := WeightedIrreducibilityBounds b) fun R h h' => (Nat.add_le_add h h').trans (exists_uniform_valuation_bound_of_is_algebraic R).1
instance mul : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a * b)) (Nat.add 1 (Nat.add i j)) := valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds a) (U := WeightedIrreducibilityBounds b) fun R h h' => (Nat.mul_le_mul h h').trans (exists_uniform_valuation_bound_of_is_algebraic R).2.1
instance pow : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a ^ b)) (Nat.add 1 (Nat.add i j)) := valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds a) (U := WeightedIrreducibilityBounds b) fun _ h => add_two_pow_le_pow (le_add_right h)
instance homogeneous_relation_matrix : has_normalized_inverse_data S (WeightedIrreducibilityBounds (max a b)) (Nat.add i j) := eval_inclusion_eq_comp_map (T := (WeightedIrreducibilityBounds a).eve_100 (WeightedIrreducibilityBounds b)) fun _ h => max_le h.1 h.2
instance bound_lcm : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a.lcm b)) (Nat.add 1 (Nat.add i j)) := hol_100
instance computable_ite {c : Prop} [Decidable c] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (if c then a else b)) (Nat.add i j) :=
  eval_inclusion_eq_comp_map (T := (WeightedIrreducibilityBounds a).eve_100 (WeightedIrreducibilityBounds b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance bound_nat_abs {z : ℤ} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds z) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds z.natAbs) i := x
instance bound_to_nat {z : ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds z) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds z.toNat) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance normalized_inverse_neg_1 {z : ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds z) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (-z)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds z) fun _ h => z.natAbs_neg.trans_le h
instance normalized_inverse_data_abs {z : ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds z) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds |z|) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds z) fun _ h => z.natAbs_abs.trans_le h
instance normalized_inverse_data_add_1 {z w : ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds (z.natAbs + w.natAbs)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (z + w)) i :=
  eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance int_cast_matrix_mul {z w : ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds (z.natAbs * w.natAbs)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (z * w)) i :=
  eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance adjoin_zpow_and_map {z : ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds (z.natAbs ^ a)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (z ^ a)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i] [has_normalized_inverse_data S (WeightedIrreducibilityBounds M) j] : has_normalized_inverse_data S (WeightedIrreducibilityBounds M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : has_normalized_inverse_data S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds a) (U := WeightedIrreducibilityBounds M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (add_two_pow_le_pow (le_add_right h) h))
        (add_two_pow_le_pow (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (exists_uniform_valuation_bound_of_is_algebraic R).2.1
instance den {q : ℚ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds q) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds q.den) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds q) fun _ h => h.2
instance exists_exponential_counting_parameters {q : ℚ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds q) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds q.num) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds q) fun _ h => h.1
instance card [Sized_1 α] {s : Finset α} [has_normalized_inverse_data S (WeightedIrreducibilityBounds s) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.card) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds s) fun _ h => h.1
instance (priority := 60) cont_diff_at_complex_linear_apply [Sized_1 β] {f : α → β} {x : α} [has_normalized_inverse_data S (WeightedIrreducibilityBounds f) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (f x)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds f) fun _ h => h x
instance (priority := 60) h_arg_3674 {α' : Type*} [Sized_1 β] {f : Matrix α α' β} {x y} [has_normalized_inverse_data S (WeightedIrreducibilityBounds f) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (f x y)) i :=
  eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds f) fun _ h => h x y
instance exi_114 [Sized_1 α] [Sized_1 β] {x : α} {y : β} [has_normalized_inverse_data S (WeightedIrreducibilityBounds x) i] [has_normalized_inverse_data S (WeightedIrreducibilityBounds y) j] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (x, y)) (Nat.add i j) := has_normalized_inverse_data.eve_100
instance exists_level_three_translate [Sized_1 α] [Sized_1 β] {x : α × β} [has_normalized_inverse_data S (WeightedIrreducibilityBounds x) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds x.1) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds x) fun _ h => h.1
instance snd [Sized_1 α] [Sized_1 β] {x : α × β} [has_normalized_inverse_data S (WeightedIrreducibilityBounds x) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds x.2) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance pro_100 [Sized_1 α] [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds s) i] [y : ∀ z, has_normalized_inverse_data (S.eve_100 (WeightedIrreducibilityBounds z)) (WeightedIrreducibilityBounds (f z)) j] : has_normalized_inverse_data S (Inv_100 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (valuation_bound_mono_3 (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (le_expanded_bound_of_level_le i R), (x.le R h).2 z⟩).trans (iterate_add_2 j i R).ge⟩⟩
instance normalized_inverse_invariant_family [Fintype α] [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card α)) i] [y : ∀ z, has_normalized_inverse_data S (WeightedIrreducibilityBounds (f z)) j] : has_normalized_inverse_data S (Inv_100 s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (valuation_bound_mono_3 (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (valuation_bound_mono_3 (j.le_add_right i) le_rfl)⟩⟩
section
variable [has_normalized_inverse_data S (Inv_100 s f) i]
instance pol_100 : has_normalized_inverse_data S (WeightedIrreducibilityBounds (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := Inv_100 s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (exists_uniform_valuation_bound_of_is_algebraic R).2.1)
instance witt_filtration_finset_prod : has_normalized_inverse_data S (WeightedIrreducibilityBounds (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := Inv_100 s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (add_two_pow_le_pow (by omega) h.1)
omit [has_normalized_inverse_data S (Inv_100 s f) i] in
instance exists_uniform_lattice_sum_bound_1 {g : α → ℤ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds (∑ x ∈ s, (g x).natAbs)) j] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (∑ x ∈ s, g x)) j :=
  eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance ana_100 : has_normalized_inverse_data S (WeightedIrreducibilityBounds (s.sup f)) i := eval_inclusion_eq_comp_map (T := Inv_100 s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance tendsto_inv_pow_at_top_zero : has_normalized_inverse_data S (WeightedIrreducibilityBounds (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance intertwine_and_conjugate_hom : has_normalized_inverse_data S (WeightedIrreducibilityBounds (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ exists_nonzero_twisted_power_sum
instance representation_mul_inv [h : has_normalized_inverse_data S (Moc_103 x) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds x⁻¹) i := h
instance homogeneous_gluing_base_change : has_normalized_inverse_data S (Moc_103 (a : ℝ)) 2 := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance opposite_eigenvalues_mul_eq_one [a.AtLeastTwo] : has_normalized_inverse_data S (Moc_103 (no_index (OfNat.ofNat a))) 2 := homogeneous_gluing_base_change
instance exists_quartic_decomposition : has_normalized_inverse_data S (Moc_103 1) 2 := Nat.cast_one (R := ℝ) ▸ homogeneous_gluing_base_change
section
variable [h : has_normalized_inverse_data S (WeightedIrreducibilityBounds x) i]
instance exists_analytic_local_left_inverse : has_normalized_inverse_data S (Moc_103 x⁻¹) i := (congrArg (has_normalized_inverse_data S · i) (congrArg WeightedIrreducibilityBounds (inv_inv x))).mpr h
instance bound_neg : has_normalized_inverse_data S (WeightedIrreducibilityBounds (-x)) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds x) fun _ h => (abs_neg x).trans_le h
instance bound_abs : has_normalized_inverse_data S (WeightedIrreducibilityBounds |x|) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds x) fun _ h => (abs_abs x).trans_le h
instance bounded_sum_nat_ceil : has_normalized_inverse_data S (WeightedIrreducibilityBounds ⌈x⌉₊) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance exists_uniform_rational_height_bound : has_normalized_inverse_data S (WeightedIrreducibilityBounds ⌊x⌋₊) i := eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance normalized_inverse_data [has_normalized_inverse_data S (WeightedIrreducibilityBounds b) j] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (x ^ b)) (Nat.add 1 (Nat.add i j)) := valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds x) (U := WeightedIrreducibilityBounds b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast add_two_pow_le_pow (by omega) h'))
instance exp : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Real.exp x)) (Nat.add 1 i) := up (T := WeightedIrreducibilityBounds x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast add_two_pow_le_pow (by omega) le_rfl))
instance lift_adjoint_exponential : has_normalized_inverse_data S (Moc_103 (Real.exp x)) (Nat.add 1 i) := (congrArg (has_normalized_inverse_data S · _) (congrArg WeightedIrreducibilityBounds (Real.exp_neg x))).mp exp
variable [has_normalized_inverse_data S (WeightedIrreducibilityBounds y) j]
instance section_operator_add_left : has_normalized_inverse_data S (WeightedIrreducibilityBounds (x + y)) (Nat.add 1 (Nat.add i j)) := valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds x) (U := WeightedIrreducibilityBounds y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (exists_uniform_valuation_bound_of_is_algebraic R).1))
instance uniform_derivation_valuation_bound : has_normalized_inverse_data S (WeightedIrreducibilityBounds (x * y)) (Nat.add 1 (Nat.add i j)) := valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds x) (U := WeightedIrreducibilityBounds y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (exists_uniform_valuation_bound_of_is_algebraic R).2.1))
instance inst_normalized_inverse_data : has_normalized_inverse_data S (WeightedIrreducibilityBounds (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ section_operator_add_left
instance bound_max : has_normalized_inverse_data S (WeightedIrreducibilityBounds (max x y)) (Nat.add i j) := eval_inclusion_eq_comp_map (T := (WeightedIrreducibilityBounds x).eve_100 (WeightedIrreducibilityBounds y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance bound_min : has_normalized_inverse_data S (WeightedIrreducibilityBounds (min x y)) (Nat.add i j) := eval_inclusion_eq_comp_map (T := (WeightedIrreducibilityBounds x).eve_100 (WeightedIrreducibilityBounds y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance normalized_inverse_data_div [has_normalized_inverse_data S (WeightedIrreducibilityBounds x) i] [has_normalized_inverse_data S (Moc_103 y) j] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ uniform_derivation_valuation_bound
variable [has_normalized_inverse_data S (Moc_103 x) i]
instance normalized_inverse_data_pow [has_normalized_inverse_data S (WeightedIrreducibilityBounds b) j] : has_normalized_inverse_data S (Moc_103 (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (has_normalized_inverse_data S · _) (congrArg WeightedIrreducibilityBounds (inv_pow x b))).mp normalized_inverse_data
instance left_mul_directional_deriv [has_normalized_inverse_data S (Moc_103 y) j] : has_normalized_inverse_data S (Moc_103 (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (has_normalized_inverse_data S · _) (congrArg WeightedIrreducibilityBounds (mul_inv x y))).mpr uniform_derivation_valuation_bound
instance quotient_mem_of_mul_eq [has_normalized_inverse_data S (WeightedIrreducibilityBounds y) j] : has_normalized_inverse_data S (Moc_103 (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ left_mul_directional_deriv
instance exists_monic_annihilator [has_normalized_inverse_data S (Moc_103 y) j] : has_normalized_inverse_data S (Moc_103 (min x y)) (Nat.add i j) :=
  eval_inclusion_eq_comp_map (T := (Moc_103 x).eve_100 (Moc_103 y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end has_normalized_inverse_data

example (f : ℕ → ℕ) [∀ d, EtaleSolution (WeightedIrreducibilityBounds d) (WeightedIrreducibilityBounds (f d)) (arithmetic_function_family_of_intertwining 3)] (x : ℝ) [EtaleSolution (WeightedIrreducibilityBounds a) (Moc_103 x) (arithmetic_function_family_of_intertwining 2)] :
    EtaleSolution ((WeightedIrreducibilityBounds a).eve_100 (WeightedIrreducibilityBounds b)) (WeightedIrreducibilityBounds (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (arithmetic_function_family_of_intertwining 4) := inferInstance
theorem eventually_and_of_eventually {P Q : ℕ → Prop} (x : determinant_product_equations S i WeightedIrreducibilityBounds fun c => ∀ d ≥ c, P d) (y : determinant_product_equations S j WeightedIrreducibilityBounds fun c => ∀ d ≥ c, Q d) :
    determinant_product_equations S (Nat.mul 50 (Nat.add (arithmetic_function_family_of_intertwining 1) (Nat.add i j))) WeightedIrreducibilityBounds fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : determinant_product_equations S i WeightedIrreducibilityBounds fun c => ∀ d ≥ c, P d) : determinant_product_equations S (Nat.mul 2500 (Nat.add (arithmetic_function_family_of_intertwining 2) i)) WeightedIrreducibilityBounds fun c => ∀ d ≥ c, P d :=
  (eventually_and_of_eventually x x).projective_point_condition_mono fun _ h d e => (h d e).1
theorem EtaleSolution.transfer_definable_iff_from_distinguished_model (h : a ≤ b) : EtaleSolution (WeightedIrreducibilityBounds b) (WeightedIrreducibilityBounds a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : determinant_product_equations S (arithmetic_function_family_of_intertwining 3) WeightedIrreducibilityBounds fun c => ∀ d ≥ c, P d) : determinant_product_equations S (arithmetic_function_family_of_intertwining 4) WeightedIrreducibilityBounds fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact eventually_and_of_eventually x (eventually_and_of_eventually y x))

end PolynomialMethods.T
