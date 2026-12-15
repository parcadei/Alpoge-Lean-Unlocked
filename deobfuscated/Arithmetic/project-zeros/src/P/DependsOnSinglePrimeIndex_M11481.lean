module

public import P.EventFunctionalMono_M01722
public import P.CardCarryPairsLe_M32900

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueSums

variable {q q' : ℕ}

theorem depends_on_single_prime_index (q l : ℕ) :
    DependsOn (exists_geometric_bound_of_generators q l) (({sum_sq_norm_inner_matrix_mul_vec_eq q l} : Finset prime_measure_index) : Set prime_measure_index) := fun ω ω' e =>
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q)) (e _ (by simp))

def thr_101 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (fin_equiv_zmod q)
theorem bounded_residue_coordinates_unique [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : characteristic_locus) :
    exists_geometric_bound_of_generators q l ω = thr_101 h l (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l)) := rfl

theorem uniformization_of_modulus_ge_two [NeZero q] (h : 2 ≤ q) (l : ℕ) : siegel_uniformization_1 (exists_geometric_bound_of_generators q l) :=
  FiniteMeasureModels.siegel_uniformization_of_card_eq (factorial_exp_bound_spec h l)
    ((FiniteMeasureModels.singleton_configuration_card h l).trans (ZMod.card q).symm)

theorem indep_coordinate_rest {l l' : ℕ} (ne : sum_sq_norm_inner_matrix_mul_vec_eq q l ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' l') : Indep (exists_geometric_bound_of_generators q l) (exists_geometric_bound_of_generators q' l') :=
  indep_of_disjoint_supports (depends_on_single_prime_index q l) (depends_on_single_prime_index q' l') (Finset.disjoint_singleton.2 ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (prime_level : ℕ) (q' prime_exponent : ℕ)

def integer_shift (v : ℤ) (ω : characteristic_locus) : characteristic_locus :=
  Function.update ω (sum_sq_norm_inner_matrix_mul_vec_eq q prime_level) ((thr_101 h prime_level).symm (exists_geometric_bound_of_generators q prime_level ω - (v * (exists_geometric_bound_of_generators q' prime_exponent ω).val : ℤ)))

theorem integer_shift_first_residue (v : ℤ) (ω : characteristic_locus) :
    exists_geometric_bound_of_generators q prime_level (integer_shift h prime_level q' prime_exponent v ω) = exists_geometric_bound_of_generators q prime_level ω - (v * (exists_geometric_bound_of_generators q' prime_exponent ω).val : ℤ) := by
  simp [integer_shift, bounded_residue_coordinates_unique h]

theorem integer_shift_eq_self (v : ℤ) (ω : characteristic_locus) {n : prime_measure_index} (hn : n ≠ sum_sq_norm_inner_matrix_mul_vec_eq q prime_level) :
    integer_shift h prime_level q' prime_exponent v ω n = ω n := Function.update_of_ne hn _ _

theorem integer_shift_zero (ω : characteristic_locus) : integer_shift h prime_level q' prime_exponent 0 ω = ω := by simp [integer_shift, bounded_residue_coordinates_unique h]

variable {prime_level q' prime_exponent} (ne : sum_sq_norm_inner_matrix_mul_vec_eq q prime_level ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' prime_exponent)
include ne
theorem integer_shift_second_residue (v : ℤ) (ω : characteristic_locus) : exists_geometric_bound_of_generators q' prime_exponent (integer_shift h prime_level q' prime_exponent v ω) = exists_geometric_bound_of_generators q' prime_exponent ω :=
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q')) (integer_shift_eq_self h prime_level q' prime_exponent v ω (Ne.symm ne))

theorem integer_shift_add (v v' : ℤ) (ω : characteristic_locus) :
    integer_shift h prime_level q' prime_exponent v (integer_shift h prime_level q' prime_exponent v' ω) = integer_shift h prime_level q' prime_exponent (v + v') ω := by
  have hX := integer_shift_first_residue h prime_level q' prime_exponent v' ω
  have hY := integer_shift_second_residue h ne v' ω
  unfold integer_shift at *
  rw [Function.update_idem, hX, hY]
  exact congrArg (fun x => Function.update ω (sum_sq_norm_inner_matrix_mul_vec_eq q prime_level) ((thr_101 h prime_level).symm x)) (by push_cast; ring)

def integer_shift_perm (v : ℤ) : Equiv.Perm characteristic_locus where
  toFun := integer_shift h prime_level q' prime_exponent v
  invFun := integer_shift h prime_level q' prime_exponent (-v)
  left_inv ω := by rw [integer_shift_add h ne, neg_add_cancel, integer_shift_zero]
  right_inv ω := by rw [integer_shift_add h ne, add_neg_cancel, integer_shift_zero]

theorem renaming_integer_shift (v : ℤ) : Renaming (integer_shift_perm h ne v) {sum_sq_norm_inner_matrix_mul_vec_eq q prime_level, sum_sq_norm_inner_matrix_mul_vec_eq q' prime_exponent} := by
  refine ⟨fun ω => funext fun n => integer_shift_eq_self h prime_level q' prime_exponent v ω fun e => n.2 (by simp [e]),
    fun ω ω' e => ?_⟩
  have total_degree_X_and_coeff_le_one := depends_on_single_prime_index q prime_level fun n hn => congrFun e ⟨n, by simp_all⟩
  have weierstrass_coordinate_data := depends_on_single_prime_index q' prime_exponent fun n hn => congrFun e ⟨n, by simp_all⟩
  refine funext fun ⟨n, hn⟩ => show integer_shift h prime_level q' prime_exponent v ω n = integer_shift h prime_level q' prime_exponent v ω' n from ?_
  by_cases hx : n = sum_sq_norm_inner_matrix_mul_vec_eq q prime_level
  · subst hx; simp [integer_shift, total_degree_X_and_coeff_le_one, weierstrass_coordinate_data]
  · simp only [integer_shift_eq_self h prime_level q' prime_exponent v _ hx, congrFun e ⟨n, hn⟩]

def integer_residue_coordinate (v : ℤ) : residue_coordinate_space := ⟨integer_shift_perm h ne v, _, renaming_integer_shift h ne v⟩
theorem character_add (v v' : ℤ) : integer_residue_coordinate h ne (v + v') = integer_residue_coordinate h ne v * integer_residue_coordinate h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (integer_shift_add h ne v v' ω).symm)

theorem level_shift_formula (v : ℤ) :
    prime_power_lift_condition_reindex (integer_residue_coordinate h ne v) (exists_geometric_bound_of_generators q prime_level) = fun ω => exists_geometric_bound_of_generators q prime_level ω + (v * (exists_geometric_bound_of_generators q' prime_exponent ω).val : ℤ) :=
  funext fun ω => (integer_shift_first_residue h prime_level q' prime_exponent (-v) ω).trans (by push_cast; ring)

theorem generator_bound_invariant (v : ℤ) : prime_power_lift_condition_reindex (integer_residue_coordinate h ne v) (exists_geometric_bound_of_generators q' prime_exponent) = exists_geometric_bound_of_generators q' prime_exponent :=
  funext fun ω => integer_shift_second_residue h ne (-v) ω

end Shift

end Ari_102.PrimeLocalAnalysis.ResidueSums
