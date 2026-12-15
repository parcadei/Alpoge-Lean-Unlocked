import P.PowerSeriesEvaluationCondition_M24435
import P.IsDependentOverSetMono_M79974
import P.ExistsResidueSpecialization_M59423

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K.BoundedLieFiltration
open Matrix MvPolynomial AckermannBounds_1

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem det_complexity_bound [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, is_dependent_over_set N (M i j)) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply exists_uniform_valuation_bound_of_is_algebraic 4 8]
  refine dependent_sum_of_card_le_1 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (iterate_le_iterate_of_le (by norm_num : 1 ≤ 8) N))
  · have := t.trans (le_iterate_bounded_step 4 N)
    rw [Function.iterate_add_apply exists_uniform_valuation_bound_of_is_algebraic 4 4]
    exact dependent_mul (exists_int_eq_coordinate (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (dependent_finset_prod_1 c fun i _ => h _ i) this
theorem small (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, is_dependent_over_set N (T i j))
    (hV : ∀ z, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := sum_100 T
  have s : ∀ i j, is_dependent_over_set N ((T.submatrix f id)ᴴ i j) := fun i j => (arithmetic_valuation_condition_holds N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply exists_uniform_valuation_bound_of_is_algebraic 4 4]
    exact dependent_sum_of_card_le_1 (c.trans (le_iterate_bounded_step 4 N)) fun x _ => dependent_mul (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine valuation_mul_vec_lt_one_1 (fun i j => hV _ (is_dependent_over_set_mono_1 (s i j) (le_iterate_bounded_step 20 N))) (valuation_mul_vec_lt_one_1 (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (le_iterate_bounded_step 8 N)
  have d := fun {M : Matrix κ κ ℂ} => det_complexity_bound t' (k.trans (c.trans (le_iterate_bounded_step 8 N))) (M := M)
  rw [Function.iterate_add_apply exists_uniform_valuation_bound_of_is_algebraic 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (dependent_inv (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using exists_int_eq_coordinate (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), zero_is_dependent (one_le_two.trans t'), g x y]
theorem flat (he : polynomial_matrix_kernel_and_preimage_bounds) (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) : mul_vec_preimage_with_coefficients_in_set := fun σ μ ν _ _ R M g c c' h p pp l V wed_100 => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : exists_uniform_valuation_bound_of_is_algebraic^[20] (exists_uniform_valuation_bound_of_is_algebraic (A 1 (R + 1))) ≤ A 3 R := (special_linear_small_rank (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[20] (exists_uniform_valuation_bound_of_is_algebraic (A 1 (R + 1)))) z → z ∈ V := fun z a => (arithmetic_valuation_condition_holds _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V wed_100
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ exists_uniform_valuation_bound_of_is_algebraic D := le_trans (by omega) (le_iterate_bounded_step 1 D)
  refine generic_relations_of_coeff_bounds (P := is_dependent_over_set R) (zero_is_dependent (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (is_dependent_over_set_mono_1 ((hN i j).2 m) (r.trans (le_iterate_bounded_step 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := exists_coordinates_of_supported_coefficients fun j => s2 _ (v1 j)
  obtain ⟨w, tez_100, twm_100⟩ := small arithmetic_valuation_condition_holds (T := coordinate_field_condition_matrix N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, exists_uniform_valuation_bound_of_is_algebraic, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => is_dependent_over_set_mono_1 (by
      classical
      rw [coordinate_field_condition_matrix, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, zero_is_dependent (by omega)]) r) hV v fun i => coefficient_matrix_mul_vec_2 v i ▸ v2 _ _
  exact ⟨_, coordinate_components_mul_vec.1 tez_100, (component_condition_iff_pointwise (P := (V.valuation · < 1)) (by simp)).2 twm_100⟩

end PolynomialMethods.K.BoundedLieFiltration
