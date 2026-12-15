module
public import P.FactorialExpBoundSize_M51849

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {p n H N' : ℕ} {v : ℤ}

def prime_power_lift (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def residue_lift_weight (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (prime_power_lift p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - prime_power_lift p n e R) / p

def paired_residue_lift (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  prime_power_lift p n e R - v * residue_lift_weight p n e y R R'

def residue_index_of_coordinates (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    residue_index_type_1 H N' :=
  residue_index_of_int_triple H N' (paired_residue_lift p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (paired_residue_lift p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (paired_residue_lift p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + residue_lift_weight p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def residue_index_coordinates (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : residue_index_type_1 H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((shifted_index v x : ZMod (p ^ (n + 1))), (integer_representative_1 x : ZMod (p ^ n)),
    cyclic_index _ ((shifted_index v x).toNat / p ^ (n + 1)), cyclic_index _ ((shifted_index (v + p) x).toNat / p ^ (n + 1)))

def residue_index_condition_2 (p n H N' : ℕ) (v : ℤ) (x : residue_index_type_1 H N') : Prop :=
  0 ≤ shifted_index v x ∧ shifted_index v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ shifted_index (v + p) x ∧ shifted_index (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem shifted_index_add (x : residue_index_type_1 H N') : shifted_index (v + p) x = shifted_index v x + p * integer_representative_1 x := by
  unfold shifted_index
  ring

theorem shifted_index_add_prime [NeZero p] (x : residue_index_type_1 H N') :
    ((shifted_index v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((integer_representative_1 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (shifted_index (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [prime_mul_val_cast rfl, shifted_index_add]
  push_cast
  ring

theorem residue_index_left_inverse [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : residue_index_type_1 H N'}
    (hx : residue_index_condition_2 p n H N' v x) : residue_index_of_coordinates p n H N' v (residue_index_coordinates p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : prime_power_lift p n (shifted_index v x : ZMod (p ^ (n + 1)))
      (cyclic_index (H * N' / p ^ (n + 1)) ((shifted_index v x).toNat / p ^ (n + 1))).val = shifted_index v x :=
    residue_add_mul_quotient h0 h1
  have e2 : prime_power_lift p n ((shifted_index v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((integer_representative_1 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (cyclic_index (H * N' / p ^ (n + 1)) ((shifted_index (v + p) x).toNat / p ^ (n + 1))).val = shifted_index (v + p) x := by
    rw [shifted_index_add_prime]
    exact residue_add_mul_quotient h2 h3
  have hY : residue_lift_weight p n (shifted_index v x : ZMod (p ^ (n + 1))) (integer_representative_1 x : ZMod (p ^ n))
      (cyclic_index (H * N' / p ^ (n + 1)) ((shifted_index v x).toNat / p ^ (n + 1))).val
      (cyclic_index (H * N' / p ^ (n + 1)) ((shifted_index (v + p) x).toNat / p ^ (n + 1))).val = integer_representative_1 x := by
    unfold residue_lift_weight
    rw [e1, e2, shifted_index_add, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : paired_residue_lift p n v (shifted_index v x : ZMod (p ^ (n + 1))) (integer_representative_1 x : ZMod (p ^ n))
      (cyclic_index (H * N' / p ^ (n + 1)) ((shifted_index v x).toNat / p ^ (n + 1))).val
      (cyclic_index (H * N' / p ^ (n + 1)) ((shifted_index (v + p) x).toNat / p ^ (n + 1))).val = integer_representative x := by
    unfold paired_residue_lift
    rw [hY, e1]
    unfold shifted_index
    ring
  unfold residue_index_of_coordinates residue_index_coordinates
  dsimp only
  rw [hU, hY]
  exact remainder_reconstruction hH x

theorem combine_residues_int_cast [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    combine_prime_power_residues p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using combine_residues_cast_eq (p := p) (n := n) m

def split_power_residue_coordinates (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : residue_index_type_1 H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((shifted_index v x : ZMod (p ^ n)), (integer_representative_1 x : ZMod (p ^ n))), (((shifted_index v x).toNat / p ^ n : ℕ) : ZMod p),
    cyclic_index _ ((shifted_index v x).toNat / p ^ (n + 1)), cyclic_index _ ((shifted_index (v + p) x).toNat / p ^ (n + 1)))

theorem recombine_split_eq_shifted_index [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : residue_index_type_1 H N'} (h0 : 0 ≤ shifted_index v x) :
    combine_prime_power_residues p n (split_power_residue_coordinates p n H N' v x).1.1 (split_power_residue_coordinates p n H N' v x).2.1 = (shifted_index v x : ZMod (p ^ (n + 1))) :=
  combine_residues_int_cast h0

theorem split_residue_coordinates_on_good_set [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (split_power_residue_coordinates p n H N' v) {x | residue_index_condition_2 p n H N' v x} := by
  have key : ∀ x, residue_index_condition_2 p n H N' v x → residue_index_of_coordinates p n H N' v
      (combine_prime_power_residues p n (split_power_residue_coordinates p n H N' v x).1.1 (split_power_residue_coordinates p n H N' v x).2.1, (split_power_residue_coordinates p n H N' v x).1.2,
        (split_power_residue_coordinates p n H N' v x).2.2.1, (split_power_residue_coordinates p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [recombine_split_eq_shifted_index hx.1]
    exact residue_index_left_inverse hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem factorial_bounds_ne_of_index_ne {q q' l l' : ℕ} (h : l ≠ l') : sum_sq_norm_inner_matrix_mul_vec_eq q l ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' l' := by
  intro e
  have e' := congrArg (fun m : prime_measure_index => m.2) e
  simp only [sum_sq_norm_inner_matrix_mul_vec_eq] at e'
  exact h e'

theorem card_residue_index (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (residue_index_type_1 H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (prime_index_window_2 H N') (fun m => SizedAtLeastTwo.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨factorial_bounds_ne_of_index_ne (by omega), factorial_bounds_ne_of_index_ne (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact factorial_bounds_ne_of_index_ne (by omega)),
    Finset.prod_singleton, factorial_exp_bound_size hH, factorial_exp_bound_size hN, factorial_exp_bound_size hN]

theorem card_residue_blocks_le [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (residue_index_type_1 H N') := by
  rw [card_residue_index hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h_loc_16318 : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left h_loc_16318 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end com_125
