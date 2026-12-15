import P.EvenHeightInequalities_M73985
import P.ValueDirectSumGeLogCard_M90858
import P.FiniteTypeOfOpenFiberPoint_M76503
import P.ExistsUniformValuationBoundOfIsAlgebra_M92289

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound
open Matrix finite_scale_index finite_scale_index.polynomial_differentiation_condition_1 AckermannBounds_1

theorem level_presentation_criterion : polynomial_coefficient_condition_5 := fun e _ Ψ b h d => local_section_differentiability_condition.level_presentation_criterion e d Ψ b h
theorem positive_definite_compression_bound : quadratic_form_product_lower_bound := fun _ _ _ _ _ _ _ _ hQ hA r adjoint_relation_of_local_coordinates hT hu _ h => PositiveMatrixLoci.positive_definite_compression_bound hQ hA r adjoint_relation_of_local_coordinates hT hu h
theorem differential_span_of_derivation_stability : absolute_value_bound_statement := fun n Q K ρ ε v hQ hK b tendsto_inv_pow_at_top_zero r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := PositiveMatrixLoci.exists_ring_model_of_galois_rat_func hQ tendsto_inv_pow_at_top_zero r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (local_section_differentiability_condition.value_direct_sum_ge_log_card hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem iterate_le_growth_bound_1 {k R : ℕ} (h : 4 * k ≤ R) : exists_uniform_valuation_bound_of_is_algebraic^[k] R ≤ A 1 R := (iterate_le_succ_level h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem fin_100.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : transform_compatible n K} (h : fin_100 R T) (l : R ≤ R') : fin_100 R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem finite_coefficients_of_rat_bounds {n R S : ℕ} (T : transform_compatible n ℚ) (b : PolynomialMethods.ContainsSpecialLinear_1 R) (l : n ≤ S) (s : S ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic R)) (mul_vec_eq_zero_of_det_ne_zero : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : fin_100 (A 1 R) T := by
  have a : 3 * S ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic S) := (mat_101 mul_vec_eq_zero_of_det_ne_zero le_rfl).trans (translated_subobject_le _)
  obtain ⟨P, p0, d, c, e⟩ := PositiveMatrixLoci.exists_bounded_integer_polynomial_1 (M := exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic S)) T l (by omega) h (mat_101 (mat_101 le_rfl le_rfl) (is_unit_factorial_of_le_1 S)) (by omega)
  have iterate_five_apply := iterate_le_growth_bound_1 (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at iterate_five_apply
  refine fin_100.mono ⟨P, p0, d.trans (le_trans (by omega) (translated_subobject_le _)), fun i => (c i).trans (Nat.cast_le.2 (pow_le_span_bounded_monomials (by omega) (by omega))), ?_⟩
    ((transform_le_transform_iff (transform_le_transform_iff (transform_le_transform_iff s))).trans iterate_five_apply)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem exists_bounded_integer_polynomial_1 : differential_measure_condition_11 := fun _ _ T b l h => finite_coefficients_of_rat_bounds T b l ((translated_subobject_le _).trans (translated_subobject_le _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem finite_coefficient_bound_of_num_bound {n R : ℕ} (t : Fin 2 → transform_compatible n ℚ) (b : PolynomialMethods.ContainsSpecialLinear_1 R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    fin_100 (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine finite_coefficients_of_rat_bounds (S := 4 * R * (R * R)) _ b (by omega) (mat_101 (mat_101 r le_rfl) (mat_101 le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : transform_compatible n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem monotone_family (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem sequence_le_iterated_span_bound (k R : ℕ) : X k R ≤ (exists_uniform_valuation_bound_of_is_algebraic^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize exists_uniform_valuation_bound_of_is_algebraic^[k] R = m
    have : 3 ^ m ≤ exists_uniform_valuation_bound_of_is_algebraic m := by
      cases m with
      | zero => simp [exists_uniform_valuation_bound_of_is_algebraic]
      | succ m => exact pow_le_span_bounded_monomials (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem box_size_le_of_four_mul_le {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (sequence_le_iterated_span_bound k R).trans (Nat.cast_le.2 (iterate_le_growth_bound_1 h))
theorem polynomial_level_ideal.mono {b b' : ℝ} {D : IsHypersurfacePresentation} {y t P} (h : polynomial_level_ideal b D y t P) (exi_122 : 0 ≤ b) (l : b ≤ b') : polynomial_level_ideal b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end PolynomialMethods.weighted_residue_bound
