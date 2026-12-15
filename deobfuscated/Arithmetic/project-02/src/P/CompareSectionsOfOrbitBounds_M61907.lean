module
public import P.IsUnitIffFinitePlaceEqOne_M59762

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.prime_poly_ring
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem compare_local_sections_mem {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : compare_local_sections p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def prime_polynomial_subring (O : Subring R) : Subring (prime_poly_ring p R) where
  carrier := {u | prime_polynomial_eval u ∈ O ∧ residue_polynomial_value u ∈ O}
  mul_mem' := by
    intro u v hu wed_100
    change prime_polynomial_eval u ∈ O ∧ residue_polynomial_value u ∈ O at hu
    change prime_polynomial_eval v ∈ O ∧ residue_polynomial_value v ∈ O at wed_100
    change prime_polynomial_eval (u * v) ∈ O ∧ residue_polynomial_value (u * v) ∈ O
    rw [map_mul, residue_eval_mul]
    exact ⟨O.mul_mem hu.1 wed_100.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) wed_100.2)
      (O.mul_mem (O.pow_mem wed_100.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 wed_100.2))⟩
  one_mem' := by
    change prime_polynomial_eval (1 : prime_poly_ring p R) ∈ O ∧ residue_polynomial_value (1 : prime_poly_ring p R) ∈ O
    rw [map_one, residue_polynomial_value_one]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu wed_100
    change prime_polynomial_eval u ∈ O ∧ residue_polynomial_value u ∈ O at hu
    change prime_polynomial_eval v ∈ O ∧ residue_polynomial_value v ∈ O at wed_100
    change prime_polynomial_eval (u + v) ∈ O ∧ residue_polynomial_value (u + v) ∈ O
    rw [map_add, residue_value_add_correction]
    exact ⟨O.add_mem hu.1 wed_100.1, O.add_mem (O.add_mem hu.2 wed_100.2) (compare_local_sections_mem hu.1 wed_100.1)⟩
  zero_mem' := by
    change prime_polynomial_eval (0 : prime_poly_ring p R) ∈ O ∧ residue_polynomial_value (0 : prime_poly_ring p R) ∈ O
    rw [map_zero, residue_value_zero]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change prime_polynomial_eval u ∈ O ∧ residue_polynomial_value u ∈ O at hu
    change prime_polynomial_eval (-u) ∈ O ∧ residue_polynomial_value (-u) ∈ O
    rw [map_neg, residue_polynomial_value_neg]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (compare_local_sections_mem hu.1 (O.neg_mem hu.1))⟩

theorem mem_prime_subring_iff {O : Subring R} {u : prime_poly_ring p R} :
    u ∈ prime_polynomial_subring p O ↔ prime_polynomial_eval u ∈ O ∧ residue_polynomial_value u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem compare_sections_of_orbit_bounds {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : compare_local_sections p a b ∈ O :=
  compare_local_sections_mem ha hb

theorem teichmuller_mem_prime_subring {O : Subring R} {a : R} (ha : a ∈ O) : witt_weight_bound_teichmuller a ∈ prime_polynomial_subring p O := by
  rw [mem_prime_subring_iff, prime_eval_teichmuller, residue_teichmuller_eq_zero]
  exact ⟨ha, O.zero_mem⟩

theorem map_mem_prime_polynomial_subring {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : prime_poly_ring p R) :
    map_cell_measure f u ∈ prime_polynomial_subring p O := by
  rw [mem_prime_subring_iff, prime_polynomial_eval_map, residue_value_map]
  exact ⟨hf _, hf _⟩

private theorem eval_mem_prime_subring {O : Subring R} {Q : (prime_poly_ring p R)[X]} (hQ : ∀ i, Q.coeff i ∈ prime_polynomial_subring p O)
    {y : prime_poly_ring p R} (hy : y ∈ prime_polynomial_subring p O) : Q.eval y ∈ prime_polynomial_subring p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem inv_mem_prime_subring_of_eval {O : Subring R} {u v : prime_poly_ring p R} (hu : u ∈ prime_polynomial_subring p O) (h : u * v = 1)
    (wed_100 : prime_polynomial_eval v ∈ O) : v ∈ prime_polynomial_subring p O := by
  have h0 := congrArg prime_polynomial_eval h
  rw [map_mul, map_one] at h0
  have h1 := congrArg residue_polynomial_value h
  rw [residue_value_mul_1, residue_polynomial_value_one] at h1
  have ten_101 : (prime_polynomial_eval u * prime_polynomial_eval v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : residue_polynomial_value v = -(prime_polynomial_eval v ^ p * (prime_polynomial_eval v ^ p * residue_polynomial_value u)) := by
    linear_combination prime_polynomial_eval v ^ p * h1 - residue_polynomial_value v * ten_101
  rw [mem_prime_subring_iff] at hu ⊢
  rw [hv1]
  exact ⟨wed_100, O.neg_mem (O.mul_mem (O.pow_mem wed_100 _) (O.mul_mem (O.pow_mem wed_100 _) hu.2))⟩

theorem eval_prime_const_add (Q : (prime_poly_ring p R)[X]) (y : prime_poly_ring p R) (b : R) :
    Q.eval (y + prime_poly_const b) = Q.eval y + prime_poly_const (prime_polynomial_eval ((derivative Q).eval y) ^ p * b) := by
  have h2 : (prime_poly_const b : prime_poly_ring p R) ^ 2 = 0 := by rw [sq, constant_product_vanishes]
  rw [eval_add_of_sq_eq_zero Q y _ h2, mul_prime_poly_const]

theorem mem_prime_subring_of_simple_root {O : Subring R} {Q : (prime_poly_ring p R)[X]} (hQ : ∀ i, Q.coeff i ∈ prime_polynomial_subring p O)
    {y : prime_poly_ring p R} (h0 : Q.eval y = 0) (hy : prime_polynomial_eval y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * prime_polynomial_eval ((derivative Q).eval y) = 1) : y ∈ prime_polynomial_subring p O := by
  have exi_115 := eval_prime_const_add Q (witt_weight_bound_teichmuller (prime_polynomial_eval y)) (residue_polynomial_value y)
  rw [teichmuller_add_residue_eq, h0] at exi_115
  have hd : prime_polynomial_eval ((derivative Q).eval (witt_weight_bound_teichmuller (prime_polynomial_eval y))) = prime_polynomial_eval ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, prime_eval_teichmuller]
  rw [hd] at exi_115
  have he := congrArg residue_polynomial_value exi_115
  rw [residue_value_zero, residue_value_add_prime_poly_const] at he
  have hE := (mem_prime_subring_iff.1 (eval_mem_prime_subring hQ (teichmuller_mem_prime_subring (p := p) hy))).2
  have ten_101 : (c * prime_polynomial_eval ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : residue_polynomial_value y = -(c ^ p * residue_polynomial_value (Q.eval (witt_weight_bound_teichmuller (prime_polynomial_eval y)))) := by
    linear_combination (-c ^ p) * he - residue_polynomial_value y * ten_101
  refine mem_prime_subring_iff.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end w_arith.scalar_extension_condition_1.prime_poly_ring
