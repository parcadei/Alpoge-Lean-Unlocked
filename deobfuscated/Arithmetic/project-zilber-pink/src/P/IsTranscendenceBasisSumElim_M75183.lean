import P.ExistsLocalAnalyticTest_M73067
import P.VanishingOfHomogeneousSaturation_M01923
import P.CountLeSuccHeightMulPi_M38075
import P.ExistsIntegralAdjointSeparator_M62955

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.bounded_integral_flat_relation

theorem is_transcendence_basis_sum_elim {n : ℕ} {V : RootCorootAxioms n} (p : complex_coordinate_condition n ℤ → Prop) (h : V ≤ Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → complex_coordinate_condition n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l)) := by
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, map_ring_bifiltration_exp_mul_exp, h.trans f2.ge⟩

open Polynomial in
theorem exists_bounded_coordinate_translates : finite_matrix_compatibility := fun D => by
  obtain ⟨t₀, h0⟩ := MatrixNorm_1.exists_algebraic_specialization_unit D
  obtain ⟨c₁, pj⟩ := proj_comp_smul_add t₀
  obtain ⟨A, -, hA⟩ := holds_after_finite_extension.AnalyticMap_3.smooth_bilinear_compact_bound (toBilin' (scaled_mul_mem_filtration D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := exists_simple_lie_algebra_realization ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp bounded_bilinear_relation_complexity ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace bounded_bilinear_relation_complexity := bounded_bilinear_relation_complexity.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp bounded_bilinear_relation_complexity ⊢
  obtain ⟨l, w, analytic_at_of_local_condition, tez_100, twm_100, analytic_tensor_entry⟩ := pj V y Y h sp
  obtain ⟨m, g, exi_136, g1, -, g2⟩ := is_transcendence_basis_sum_elim (fun a => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V ∧ ∀ i, |a i| ≤ Y) (algebraic_independent_of_adjoin_eq_top sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← int_109] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) tez_100)))
  obtain ⟨ν, n1, power_growth_estimate_of_le_pow⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w + ∑ l, (ν l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l)) P ≠ 0 := by
    by_contra! z
    have := exists_finite_analytic_test _ _ bounded_bilinear_relation_complexity z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : complex_coordinate_condition D.n ℤ, ∑ l, (ν l : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (g l) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.sum_apply], fun i =>
      (norm_sq_mul_pow_le_sum_of_squares (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (int_109 ▸ Nat.mul_le_mul_right _ exi_136))⟩
  have mul_vec_eq_zero_of_det_ne_zero : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at power_growth_estimate_of_le_pow
  have e : ∀ (k : ℤ) (u : complex_coordinate_condition D.n ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k • u + s) = (k : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s := fun k u => funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -killing_pairing_ne_zero D (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t₀) + cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s) :=
      funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    have evr_100 := hA (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)) x
    have blm_100 : ‖cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]; exact_mod_cast s2 i
    have def_100 := mul_le_mul_of_nonneg_right (mul_le_mul hK blm_100 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have par_102 := h0 x hx
    have auxiliary_height_bound := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast analytic_at_of_local_condition : (1 : ℝ) ≤ l) par_102 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at evr_100
    rw [killing_pairing_ne_zero] at auxiliary_height_bound
    rw [e', killing_pairing_ne_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, deformed_anticommutator⟩ := order_ideal_card_bound (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ tez_100) mul_vec_eq_zero_of_det_ne_zero) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, twm_100 x hx, smul_zero]
  · refine ⟨_, x, x1, deformed_anticommutator, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (analytic_tensor_entry i) (Int.natCast_nonneg _)

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
