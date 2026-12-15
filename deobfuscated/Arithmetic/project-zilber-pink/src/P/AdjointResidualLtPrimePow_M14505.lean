module
public import P.ResiduePairLift_M41975
public import P.FiniteRangeComparison_M77547

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem adjoint_residual_lt_prime_pow {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q) (o : characteristic_locus) : 0 ≤ exists_uniform_adjoint_residual_bound X o ∧ exists_uniform_adjoint_residual_bound X o < q := by
  unfold exists_uniform_adjoint_residual_bound
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem integer_residue_observable_mem_icc {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (wed_100 : |v| ≤ 3 * H) (o : characteristic_locus) :
    integer_residue_observable H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨tendsto_inv_pow_at_top_zero, r1⟩ := adjoint_residual_lt_prime_pow (exists_geometric_bound_of_generators H 0) o
  obtain ⟨a0, a1⟩ := adjoint_residual_lt_prime_pow (exists_geometric_bound_of_generators N' 1) o
  obtain ⟨exi_122, evr_100⟩ := adjoint_residual_lt_prime_pow (exists_geometric_bound_of_generators N' 2) o
  have h_ne_zero_173 : (0 : ℤ) ≤ H := by positivity
  have hY : |exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 2) o - exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have h_loc_12185 : |v * (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 2) o - exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul wed_100 hY (abs_nonneg _) (by positivity)
  have h_analytic_40 : (H : ℤ) * exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le h_ne_zero_173
  have h_le_2472 : 0 ≤ (H : ℤ) * exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o := mul_nonneg h_ne_zero_173 a0
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := abs_le.mp h_loc_12185
  rw [Finset.mem_Icc]
  unfold integer_residue_observable integer_observable integer_coordinate_1
  push_cast
  constructor <;> nlinarith

theorem card_int_interval_le_sq {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def prime_power_residue_pair_digit (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem residue_index_injective {p n c : ℕ} [NeZero p] : Function.Injective (prime_power_residue_pair_digit p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have wed_100 : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [prime_power_residue_pair_digit] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (wed_100 _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (wed_100 _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [prime_power_residue_pair_digit] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem card_prime_window_functions {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : prime_index_window H N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (prime_index_window H N') fun m => SizedAtLeastTwo.size m]
  unfold prime_index_window
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [sum_sq_norm_inner_matrix_mul_vec_eq] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [sum_sq_norm_inner_matrix_mul_vec_eq] at this), Finset.prod_singleton]
  have e0 : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem loc_integer_residue_observable (H N' : ℕ) (v : ℤ) : Loc (integer_residue_observable H N' v) := by
  have h0 : Loc (exists_geometric_bound_of_generators H 0) := ⟨_, depends_on_single_prime_index H 0⟩
  have h1 : Loc (exists_geometric_bound_of_generators N' 1) := ⟨_, depends_on_single_prime_index N' 1⟩
  have h2 : Loc (exists_geometric_bound_of_generators N' 2) := ⟨_, depends_on_single_prime_index N' 2⟩
  exact ResidueSums.loc_map_two h0 (ResidueSums.loc_map_two h1 h2 Prod.mk)
    (fun r directional_valuation_bounds => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((directional_valuation_bounds.1.val : ℕ) : ℤ)) + v * (((directional_valuation_bounds.2.val : ℕ) : ℤ) - ((directional_valuation_bounds.1.val : ℕ) : ℤ)))

theorem bounded_integer_observable_estimate {K : Type} [Field K] (W : NormalizedMeasureAction K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : characteristic_locus → ℤ} (int_109 : Loc Z)
    (h_le_7113 : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : characteristic_locus → ZMod (p ^ (n + 1))} {R : characteristic_locus → Fin c} (h_loc_3017 : Loc (exi_114 E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (h_loc_6163 : 0 ≤ τ) (h_mem_1416 : (thi_100 fun o => Z o ≠ prime_power_residue_pair_digit p n c (E o, R o)) ≤ τ) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W (exi_114 E R)) ≤ 2 * int_to_lex_product τ (2 * Real.log (H * N') + 2) := by
  have h_loc_18639 : characteristic_locus := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E h_loc_18639, R h_loc_18639)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have exh_100 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := log_le_twice_log_add_two (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine finite_range_comparison W int_109 h_loc_3017 (prime_power_residue_pair_digit p n c) (Function.invFun (prime_power_residue_pair_digit p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ h_le_7113 (fun _ => Finset.mem_univ _) h_loc_6163
    h_mem_1416 ?_ (exh_100 _ (card_int_interval_le_sq hM)) (exh_100 _ ?_)
  · refine (ResidueSums.event_functional_mono fun o h1 h2 => h1 ?_).trans h_mem_1416
    rw [h2]
    exact (Function.leftInverse_invFun residue_index_injective (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end com_125
