import P.PeriodUniformization_M24368
import P.IsRationalIsomorphismWithDenominators_M92544
import P.ExistsExponentialCountingParameters_M76154
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.ExtensionValuation_1
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem bounded_arithmetic_theta_pullback [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : BoundedArithmeticTheta X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : BoundedArithmeticTheta Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem bounded_arithmetic_theta_mono_congr [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : BoundedArithmeticTheta X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : BoundedArithmeticTheta X B' k a' b := bounded_arithmetic_theta_pullback (π := id) h l (Set.mapsTo_id _) e
theorem invariant_correspondence_pullback {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : InvariantPolynomialCorrespondence X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    InvariantPolynomialCorrespondence Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem coordinate_transform_inverse {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : complex_coordinate_condition m ℝ) :
    aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation α' y) = y := by
  rw [aeval_eq_zero_iff_of_prime_relation, aeval_eq_zero_iff_of_prime_relation, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem integral_matrix_comparison_of_iso (jac : polynomial_boundedness) {D D' : IsHypersurfacePresentation} {α N β β'} (h : D'.OrderedFamilyIso D α) (d : ∀ i k, (α i k).den ∣ N) (is_compatible_lie_extension : 0 < N) (b : AnalyticParametrization D β) (b' : AnalyticParametrization D' β') :
    ∃ J, PeriodUniformization D D' β β' (aeval_eq_zero_iff_of_prime_relation α) J (N ^ 2 * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := jac D D' α N β β' h d is_compatible_lie_extension b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, fun f u => (tensor_valuation_bound f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ coordinate_ratio_bound M k f u⟩
  refine .trans ?_ (cons_linear_combination e (s (aeval_eq_zero_iff_of_prime_relation α y)) (fun j i => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (s · j) (aeval_eq_zero_iff_of_prime_relation α y)) (J y))
  simp only [exists_auxiliary_polynomial_degree_bound, fun j => (tensor_valuation_bound _ (u j)).2 y m]

theorem period_jacobian_relation {D D' : IsHypersurfacePresentation} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : PeriodUniformization D D' β β' π J L) (t' : PeriodUniformization D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : TaggedMatrixPreservation D' M w z' Δ) (b : AnalyticParametrization D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.scalar_eq_zero_of_tangent_relation β' b y u
  obtain ⟨g, tez_100⟩ := t.wr
  obtain ⟨g', twm_100⟩ := t'.wr
  have := (tez_100 _ (fun j => t'.integral_of_derivation_valuation_bounds.2.2 _ (e'.exists_valuation_comparison_family (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (twm_100 (fun x => z' x ∘ I) (fun j => (e'.exists_valuation_comparison_family (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem exists_inverse_with_denominator_1 {D D' : IsHypersurfacePresentation} {α N} (i : D'.OrderedFamilyIso D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs) :
    ∃ α', D.OrderedFamilyIso D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨ist_101, ite_101⟩, x, x', _, A', -, u, v⟩ := ArithmeticProjectorData.exists_inverse_with_denominator i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [ist_101] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => denominator_dvd_support_gap (congrFun (congrFun u i) k) p ?_, ist_101, ite_101⟩
  rw [v]
  exact dvd_mul_left _ _
theorem bounded_theta_of_scaled_quotient {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, BoundedArithmeticTheta Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, BoundedArithmeticTheta Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : BoundedAlgebraicInteger B₁ d) (hd' : BoundedAlgebraicInteger B₂ d')
    (le : B₁ + B₂ ≤ B) (analytic_at_of_local_condition : l ≠ 0) (h_ne_zero_1027 : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    LieFactorIsomorphism Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => bounded_arithmetic_theta_mono_congr (K.bounded_theta_mul_algebraic_integer (h j) hd') le fun y _ => ?_,
    fun j => bounded_arithmetic_theta_mono_congr ((PolynomialDifferentials_4.polynomial_differentiation_property _ _ _ Y _ 0 w' 1 _ a b one_pos (K.bounded_theta_mul_algebraic_integer (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem bounded_algebraic_integer_mul {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : BoundedAlgebraicInteger B₁ d) (hd' : BoundedAlgebraicInteger B₂ d') (le : B₁ + B₂ ≤ B) : BoundedAlgebraicInteger B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem dyadic_degree_bounds {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (is_compatible_lie_extension : 0 < N) (h_loc_2383 : 0 < ν) (com_109 : 0 < k) (h_loc_20332 : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := exists_exponential_counting_parameters (c := c) b is_compatible_lie_extension h_loc_2383 (mul_pos (pow_pos is_compatible_lie_extension 2) h_loc_20332) (Nat.mul_le_mul (Nat.pow_le_pow_right is_compatible_lie_extension (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have power_growth_estimate_of_le_pow := exists_exponential_counting_parameters (c := c) (Δ := Δ) b is_compatible_lie_extension h_loc_2383 (mul_pos (pow_pos (mul_pos (pow_pos is_compatible_lie_extension 2) h_loc_20332) 2) com_109)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem polynomial_matrix_induction_step : polynomial_presentation_condition_4 := by
  intro _ jac mat_110 n
  obtain ⟨c, H⟩ := mat_110 n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam h_loc_24045 B N ν l m m' k k' b is_compatible_lie_extension h_loc_2383 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have com_109 : ∀ D : IsHypersurfacePresentation, 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℚ) D.mem)))
  have local_congruence_of_intertwining : ∀ {D : IsHypersurfacePresentation} {r M w} {z : _ → Fin r → ℂ} {β lam}, CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos is_compatible_lie_extension 2) (com_109 D')
  have le := dyadic_degree_bounds c b is_compatible_lie_extension h_loc_2383 (com_109 D) (com_109 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_loc_24045 B _ ν l l' m m' b L1 h_loc_2383 e e' (local_congruence_of_intertwining a) (local_congruence_of_intertwining a')
  obtain ⟨d', h_loc_19278, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_loc_24045 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (com_109 D)) h_loc_2383 e' e
    (local_congruence_of_intertwining a') (local_congruence_of_intertwining a)
  refine ⟨d * d', mul_ne_zero d0 h_loc_19278, bounded_algebraic_integer_mul hd hd' le, fun α i exi_145 c1 c2 => ?_⟩
  obtain ⟨α', i', h_loc_14549, ist_101, ite_101⟩ := exists_inverse_with_denominator_1 i exi_145 L1
  obtain ⟨J, t⟩ := integral_matrix_comparison_of_iso jac i exi_145 is_compatible_lie_extension a.1 a'.1
  obtain ⟨J', t'⟩ := integral_matrix_comparison_of_iso jac i' h_loc_14549 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_loc_24045 ^ w / lam ^ w') e'.pos.2.2.2.1
  have curve_point_vanishing_of_fiber_hypotheses := invariant_correspondence_pullback c2 t'.on.1 t'.on.2
  simp only [coordinate_transform_inverse ist_101] at curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨φ, f, g⟩ := t.integral_of_derivation_valuation_bounds.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    bounded_theta_of_scaled_quotient (J' := fun y => J' (aeval_eq_zero_iff_of_prime_relation α y)) (h _ J t c1) (fun j => bounded_arithmetic_theta_pullback (h' _ J' t' curve_point_vanishing_of_fiber_hypotheses j) le_rfl t.on.1 fun y _ => by rw [coordinate_transform_inverse ite_101])
      hd hd' le a.2.1 a'.2.1 hρ (period_jacobian_relation t t' (coordinate_transform_inverse ite_101) e' a'.1)⟩

end finite_scale_index.polynomial_differential_condition_15.H.ExtensionValuation_1
