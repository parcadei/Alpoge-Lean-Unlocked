module
public import P.RealWeightKernel_M71284
public import P.CombinePrimePowerResiduesMod_M54255

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

abbrev prime_index_window_2 (H N' : ℕ) : Finset prime_measure_index := {sum_sq_norm_inner_matrix_mul_vec_eq H 0, sum_sq_norm_inner_matrix_mul_vec_eq N' 1, sum_sq_norm_inner_matrix_mul_vec_eq N' 2}

abbrev residue_index_type_1 (H N' : ℕ) : Type := (m : prime_index_window_2 H N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))

theorem factorial_exp_bound_size {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq q l) = q := by
  show (sum_sq_norm_inner_matrix_mul_vec_eq q l).1 + 2 = q
  simp only [sum_sq_norm_inner_matrix_mul_vec_eq]
  omega

theorem size_pos_2 (m : prime_measure_index) : 0 < SizedAtLeastTwo.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem base_bound_mem_window : sum_sq_norm_inner_matrix_mul_vec_eq H 0 ∈ prime_index_window_2 H N' := Finset.mem_insert_self _ _

theorem first_bound_mem_window : sum_sq_norm_inner_matrix_mul_vec_eq N' 1 ∈ prime_index_window_2 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem second_bound_mem_window : sum_sq_norm_inner_matrix_mul_vec_eq N' 2 ∈ prime_index_window_2 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def residue_index_value (x : residue_index_type_1 H N') : ℤ := ((x ⟨sum_sq_norm_inner_matrix_mul_vec_eq H 0, base_bound_mem_window⟩ : ℕ) : ℤ)

def residue_index_value_1 (x : residue_index_type_1 H N') : ℤ := ((x ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 1, first_bound_mem_window⟩ : ℕ) : ℤ)

def residue_index_value_2 (x : residue_index_type_1 H N') : ℤ := ((x ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 2, second_bound_mem_window⟩ : ℕ) : ℤ)

def integer_representative (x : residue_index_type_1 H N') : ℤ := residue_index_value x + (H : ℤ) * residue_index_value_1 x

def integer_representative_1 (x : residue_index_type_1 H N') : ℤ := residue_index_value_2 x - residue_index_value_1 x

def shifted_index (v : ℤ) (x : residue_index_type_1 H N') : ℤ := integer_representative x + v * integer_representative_1 x

theorem first_digit_bounds (hH : 2 ≤ H) (x : residue_index_type_1 H N') : 0 ≤ residue_index_value x ∧ residue_index_value x < H := by
  have h : ((x ⟨sum_sq_norm_inner_matrix_mul_vec_eq H 0, base_bound_mem_window⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨sum_sq_norm_inner_matrix_mul_vec_eq H 0, base_bound_mem_window⟩).isLt (factorial_exp_bound_size hH 0)
  unfold residue_index_value
  omega

theorem second_digit_bounds (hN : 2 ≤ N') (x : residue_index_type_1 H N') : 0 ≤ residue_index_value_1 x ∧ residue_index_value_1 x < N' := by
  have h : ((x ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 1, first_bound_mem_window⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 1, first_bound_mem_window⟩).isLt (factorial_exp_bound_size hN 1)
  unfold residue_index_value_1
  omega

theorem third_digit_bounds (hN : 2 ≤ N') (x : residue_index_type_1 H N') : 0 ≤ residue_index_value_2 x ∧ residue_index_value_2 x < N' := by
  have h : ((x ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 2, second_bound_mem_window⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 2, second_bound_mem_window⟩).isLt (factorial_exp_bound_size hN 2)
  unfold residue_index_value_2
  omega

theorem generator_coordinate_cast {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : characteristic_locus) : exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators q l) o = ((o (sum_sq_norm_inner_matrix_mul_vec_eq q l) : ℕ) : ℤ) := by
  unfold exists_uniform_adjoint_residual_bound exists_geometric_bound_of_generators
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (sum_sq_norm_inner_matrix_mul_vec_eq q l)).isLt (factorial_exp_bound_size hq l))]

theorem integer_observable_eq_repr (hH : 2 ≤ H) (hN : 2 ≤ N') (o : characteristic_locus) : integer_observable H N' o = integer_representative (fin_110 (prime_index_window_2 H N') o) := by
  unfold integer_observable integer_representative residue_index_value residue_index_value_1
  rw [generator_coordinate_cast hH, generator_coordinate_cast hN]
  rfl

theorem coordinate_eq_integer_representative (hN : 2 ≤ N') (o : characteristic_locus) : integer_coordinate_1 N' o = integer_representative_1 (fin_110 (prime_index_window_2 H N') o) := by
  unfold integer_coordinate_1 integer_representative_1 residue_index_value_1 residue_index_value_2
  rw [generator_coordinate_cast hN, generator_coordinate_cast hN]
  rfl

def residue_index_of_int_triple (H N' : ℕ) (r a a' : ℤ) : residue_index_type_1 H N' := fun m =>
  ⟨((if (m : prime_measure_index) = sum_sq_norm_inner_matrix_mul_vec_eq H 0 then r else if (m : prime_measure_index) = sum_sq_norm_inner_matrix_mul_vec_eq N' 1 then a else a') %
      (SizedAtLeastTwo.size (m : prime_measure_index) : ℤ)).toNat, by
    have h1 := size_pos_2 (m : prime_measure_index)
    have h2 := Int.emod_nonneg (if (m : prime_measure_index) = sum_sq_norm_inner_matrix_mul_vec_eq H 0 then r else if (m : prime_measure_index) = sum_sq_norm_inner_matrix_mul_vec_eq N' 1 then a else a')
      (show (SizedAtLeastTwo.size (m : prime_measure_index) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : prime_measure_index) = sum_sq_norm_inner_matrix_mul_vec_eq H 0 then r else if (m : prime_measure_index) = sum_sq_norm_inner_matrix_mul_vec_eq N' 1 then a else a')
      (show (0 : ℤ) < SizedAtLeastTwo.size (m : prime_measure_index) by omega)
    omega⟩

theorem int_mod_to_nat_of_lt {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem digit_reconstruction (x : residue_index_type_1 H N') : residue_index_of_int_triple H N' (residue_index_value x) (residue_index_value_1 x) (residue_index_value_2 x) = x := by
  have hlo_156 : sum_sq_norm_inner_matrix_mul_vec_eq N' 1 ≠ sum_sq_norm_inner_matrix_mul_vec_eq H 0 := by
    intro h
    have h' := congrArg (fun n : prime_measure_index => n.2) h
    simp only [sum_sq_norm_inner_matrix_mul_vec_eq] at h'
    omega
  have h_le_6587 : sum_sq_norm_inner_matrix_mul_vec_eq N' 2 ≠ sum_sq_norm_inner_matrix_mul_vec_eq H 0 := by
    intro h
    have h' := congrArg (fun n : prime_measure_index => n.2) h
    simp only [sum_sq_norm_inner_matrix_mul_vec_eq] at h'
    omega
  have h21 : sum_sq_norm_inner_matrix_mul_vec_eq N' 2 ≠ sum_sq_norm_inner_matrix_mul_vec_eq N' 1 := by
    intro h
    have h' := congrArg (fun n : prime_measure_index => n.2) h
    simp only [sum_sq_norm_inner_matrix_mul_vec_eq] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [prime_index_window_2, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [residue_index_of_int_triple]
    rw [if_pos rfl]
    exact int_mod_to_nat_of_lt hlt
  · dsimp only [residue_index_of_int_triple]
    rw [if_neg hlo_156, if_pos rfl]
    exact int_mod_to_nat_of_lt hlt
  · dsimp only [residue_index_of_int_triple]
    rw [if_neg h_le_6587, if_neg h21]
    exact int_mod_to_nat_of_lt hlt

theorem remainder_reconstruction (hH : 2 ≤ H) (x : residue_index_type_1 H N') :
    residue_index_of_int_triple H N' (integer_representative x % H) (integer_representative x / H) (integer_representative x / H + integer_representative_1 x) = x := by
  obtain ⟨h0, h1⟩ := first_digit_bounds hH x
  have h_ne_zero_173 : (H : ℤ) ≠ 0 := by omega
  have hr : integer_representative x % H = residue_index_value x := by
    unfold integer_representative
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : integer_representative x / H = residue_index_value_1 x := by
    unfold integer_representative
    rw [Int.add_mul_ediv_left _ _ h_ne_zero_173, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show residue_index_value_1 x + integer_representative_1 x = residue_index_value_2 x by unfold integer_representative_1; ring]
  exact digit_reconstruction x

end com_125
