module
public import P.CompareLocalSections_M29027

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.prime_poly_ring
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem prime_poly_const_zero : (prime_poly_const 0 : prime_poly_ring p R) = 0 :=
  prime_residue_joint_injective (by simp) (by simp)

theorem prime_poly_const_add (a b : R) : (prime_poly_const (a + b) : prime_poly_ring p R) = prime_poly_const a + prime_poly_const b :=
  prime_residue_joint_injective (by simp) (by rw [residue_value_add_correction]; simp)

theorem prime_const_neg (a : R) : (prime_poly_const (-a) : prime_poly_ring p R) = -prime_poly_const a := by
  rw [eq_neg_iff_add_eq_zero, ← prime_poly_const_add, neg_add_cancel, prime_poly_const_zero]

theorem prime_const_eq_zero_iff {a : R} : (prime_poly_const a : prime_poly_ring p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg residue_polynomial_value h, fun h => h ▸ prime_poly_const_zero⟩

theorem residue_value_add_prime_poly_const (u : prime_poly_ring p R) (a : R) : residue_polynomial_value (u + prime_poly_const a) = residue_polynomial_value u + a := by
  rw [residue_value_add_correction]; simp

theorem residue_polynomial_value_neg (u : prime_poly_ring p R) :
    residue_polynomial_value (-u) = -residue_polynomial_value u - compare_local_sections p (prime_polynomial_eval u) (-prime_polynomial_eval u) := by
  have h := residue_value_add_correction u (-u)
  rw [add_neg_cancel, residue_value_zero, map_neg] at h
  linear_combination -h

theorem eq_const_of_prime_eval_zero {u : prime_poly_ring p R} (h : prime_polynomial_eval u = 0) : u = prime_poly_const (residue_polynomial_value u) :=
  prime_residue_joint_injective (by simp [h]) (by simp)

theorem teichmuller_add_residue_eq (u : prime_poly_ring p R) : witt_weight_bound_teichmuller (prime_polynomial_eval u) + prime_poly_const (residue_polynomial_value u) = u :=
  prime_residue_joint_injective (by simp) (by rw [residue_value_add_prime_poly_const]; simp)

@[simp] theorem teichmuller_one : (witt_weight_bound_teichmuller 1 : prime_poly_ring p R) = 1 :=
  prime_residue_joint_injective (by simp) (by simp)

theorem teichmuller_mul (a b : R) : (witt_weight_bound_teichmuller (a * b) : prime_poly_ring p R) = witt_weight_bound_teichmuller a * witt_weight_bound_teichmuller b :=
  prime_residue_joint_injective (by simp) (by rw [residue_eval_mul]; simp)

theorem teichmuller_pow (a : R) (n : ℕ) : (witt_weight_bound_teichmuller (a ^ n) : prime_poly_ring p R) = witt_weight_bound_teichmuller a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, teichmuller_mul, ih, pow_succ]

theorem eq_teichmuller_of_residue_zero {u : prime_poly_ring p R} (h : residue_polynomial_value u = 0) : u = witt_weight_bound_teichmuller (prime_polynomial_eval u) :=
  prime_residue_joint_injective (by simp) (by simp [h])

theorem trunc_surjective : Function.Surjective (trunc : WittVector p R → prime_poly_ring p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem mul_prime_poly_const (u : prime_poly_ring p R) (a : R) : u * prime_poly_const a = prime_poly_const (prime_polynomial_eval u ^ p * a) :=
  prime_residue_joint_injective (by simp) (by simp [residue_value_mul_1, zero_pow (Fact.out : p.Prime).ne_zero])

theorem constant_product_vanishes (a b : R) : (prime_poly_const a * prime_poly_const b : prime_poly_ring p R) = 0 := by
  rw [mul_prime_poly_const]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem one_add_const_mul_one_sub_const (c : R) :
    (1 + prime_poly_const c : prime_poly_ring p R) * (1 - prime_poly_const c) = 1 := by
  calc (1 + prime_poly_const c : prime_poly_ring p R) * (1 - prime_poly_const c) = 1 - prime_poly_const c * prime_poly_const c := by ring
    _ = 1 := by rw [constant_product_vanishes, sub_zero]

theorem is_unit_iff_finite_place_eq_one {u : prime_poly_ring p R} : IsUnit u ↔ IsUnit (prime_polynomial_eval u) := by
  refine ⟨fun h => h.map prime_polynomial_eval, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, prime_polynomial_eval u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : prime_polynomial_eval (u * witt_weight_bound_teichmuller b) = 1 := by simp [hb]
  have key : IsUnit (u * witt_weight_bound_teichmuller b) := by
    rw [← teichmuller_add_residue_eq (u * witt_weight_bound_teichmuller b), h0, teichmuller_one]
    exact IsUnit.of_mul_eq_one _ (one_add_const_mul_one_sub_const _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def map_cell_measure (f : R →+* S) : prime_poly_ring p R →+* prime_poly_ring p S where
  toFun u := twist_by_torsion (f (prime_polynomial_eval u)) (f (residue_polynomial_value u))
  map_one' := by exact prime_residue_joint_injective (by simp) (by simp)
  map_mul' := by exact fun x y => prime_residue_joint_injective (by simp) (by simp [residue_eval_mul])
  map_zero' := by exact prime_residue_joint_injective (by simp) (by simp)
  map_add' := by exact fun x y => prime_residue_joint_injective (by simp) (by simp [residue_value_add_correction, map_compare_local_sections])

@[simp] theorem prime_polynomial_eval_map (f : R →+* S) (u : prime_poly_ring p R) : prime_polynomial_eval (map_cell_measure f u) = f (prime_polynomial_eval u) :=
  prime_polynomial_eval_pair _ _

@[simp] theorem residue_value_map (f : R →+* S) (u : prime_poly_ring p R) : residue_polynomial_value (map_cell_measure f u) = f (residue_polynomial_value u) :=
  residue_polynomial_value_pair _ _

@[simp] theorem map_teichmuller_1 (f : R →+* S) (a : R) : map_cell_measure f (witt_weight_bound_teichmuller a : prime_poly_ring p R) = witt_weight_bound_teichmuller (f a) :=
  prime_residue_joint_injective (by simp) (by simp)

@[simp] theorem map_prime_const (f : R →+* S) (a : R) : map_cell_measure f (prime_poly_const a : prime_poly_ring p R) = prime_poly_const (f a) :=
  prime_residue_joint_injective (by simp) (by simp)

theorem map_trunc (f : R →+* S) (w : WittVector p R) : map_cell_measure f (trunc w) = trunc (WittVector.map f w) :=
  prime_residue_joint_injective (by simp) (by simp)

theorem prime_poly_map_comp (g : S →+* T) (f : R →+* S) :
    (map_cell_measure g : prime_poly_ring p S →+* prime_poly_ring p T).comp (map_cell_measure f) = map_cell_measure (g.comp f) :=
  RingHom.ext fun u => prime_residue_joint_injective (by simp) (by simp)

theorem prime_poly_eval_comp_map (f : R →+* S) :
    (prime_polynomial_eval : prime_poly_ring p S →+* S).comp (map_cell_measure f) = f.comp prime_polynomial_eval :=
  RingHom.ext fun u => by simp

end w_arith.scalar_extension_condition_1.prime_poly_ring
