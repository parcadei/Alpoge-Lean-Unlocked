import P.LiftedMatrixMulVecEqZero_M51723
import P.ValuationPowDegreeLeOfTotalDegreeLe_M83121
import P.MatrixBoundsOfEntrywiseApprox_M95548
import P.PowerBasisDifferentBound_M68619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open has_prescribed_valuation_exponents (definable_coordinate_bounds finite_coordinate_estimates)
variable {p n : ℕ} {δ : transform_compatible n ℚ}
theorem integral_rational_is_integer {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem projection_sum_smul_eq_self (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (has_prescribed_valuation_exponents.orthogonal_relation_expansion ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := integral_rational_is_integer i
  exact ⟨k, map_intCast _ _⟩
theorem aeval_complexification (P : ℚ[X]) : aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ) (P.map (algebraMap ℚ ℂ)) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev ArithmeticProjectorData (δ : transform_compatible n ℚ) := (finite_coordinate_estimates δ).toFinset
theorem mem_theta_addition_law_iff {b : ℂ} : b ∈ ArithmeticProjectorData δ ↔ b ∈ definable_coordinate_bounds δ := Set.Finite.mem_toFinset _
theorem separately_polynomial_bound {x : ArithmeticProjectorData δ → ℂ} (h : finite_scale_index.IntegralPolynomial_2.Eqv x) : ∃ P : ℚ[X], ∀ b : ArithmeticProjectorData δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := has_prescribed_valuation_exponents.exists_polynomial_on_weight_spaces (minpoly ℚ δ) (fun a => if m : a ∈ ArithmeticProjectorData δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (mem_theta_addition_law_iff.2 m), dif_pos (mem_theta_addition_law_iff.2 (has_prescribed_valuation_exponents.factorization_residue_coordinates σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (mem_theta_addition_law_iff.1 b.2)).trans (dif_pos b.2)⟩
theorem idempotent_fixed_of_congruence (h : has_prescribed_valuation_exponents.CartierOperator 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : ArithmeticProjectorData δ → V), Function.Injective l ∧
    ∀ a b d : ArithmeticProjectorData δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := has_prescribed_valuation_exponents.definable_formula_comp_1 Nat.prime_three
  have k := fun b : ArithmeticProjectorData δ => has_prescribed_valuation_exponents.ProjectiveRealization.mab_100 v o h (mem_theta_addition_law_iff.1 b.2)
  haveI : IsMulTorsionFree (has_prescribed_valuation_exponents.ProjectiveRealization.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (has_prescribed_valuation_exponents.ProjectiveRealization.aeval_mem_span_of_quotient_span v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : ArithmeticProjectorData δ → Additive (has_prescribed_valuation_exponents.ProjectiveRealization.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using has_prescribed_valuation_exponents.ProjectiveRealization.valuation_eq_one_iff_mem_and_inv v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def rational_matrix_submonoid (δ : transform_compatible n ℚ) : Submonoid (transform_compatible n ℚ) := (⨅ b : ArithmeticProjectorData δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem smul_aeval_mem_of_integral {P : ℚ[X]} {F : ℕ} (h : ∀ b : ArithmeticProjectorData δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ rational_matrix_submonoid δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem bind_constants_eq_eval (P : ℂ[X]) (h : ∀ b ∈ ArithmeticProjectorData δ, P.eval b = 0) : aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (has_prescribed_valuation_exponents.ProjectiveRealization.dvd_of_common_eval_zero s fun b m => h b (mem_theta_addition_law_iff.2 m)) (by
    rw [aeval_complexification, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem exists_adjoin_coeffs_of_valuation_cover {x : ArithmeticProjectorData δ → ℂ} (h : finite_scale_index.IntegralPolynomial_2.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : ArithmeticProjectorData δ, aeval b.1 P = x b) :
    ∃ (u : (transform_compatible n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : ArithmeticProjectorData δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := separately_polynomial_bound (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((aeval_complexification _).symm.trans (bind_constants_eq_eval s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : transform_compatible n ℚ), (minpoly ℚ δ).Separable → has_prescribed_valuation_exponents.CartierOperator 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ ArithmeticProjectorData δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (transform_compatible n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, has_prescribed_valuation_exponents.rational_polynomial_condition (definable_coordinate_bounds δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ rational_matrix_submonoid δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ rational_matrix_submonoid δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F i * F j → CartierOperator q 1 (le_pow_of_exponent_le p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F → ∀ o ∈ rational_matrix_submonoid δ, CartierOperator q 1 ((Δ : EventuallyRingHom p) • skew_adjoint_of_hermitian_contraction p o) := by
  obtain ⟨c, pro_100⟩ := finite_scale_index.IntegralPolynomial_2.pro_100 projection_sum_smul_eq_self n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s curve_point_vanishing_of_fiber_hypotheses m0 constantZero_1 weighted_value_condition h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, exists_square_decomposition_of_quartic⟩ := idempotent_fixed_of_congruence curve_point_vanishing_of_fiber_hypotheses
  have nat_matrix_to_real : (ArithmeticProjectorData δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ ArithmeticProjectorData δ) => mem_theta_addition_law_iff.2 (has_prescribed_valuation_exponents.factorization_residue_coordinates σ (mem_theta_addition_law_iff.1 m))
  obtain ⟨θ, F, f⟩ := pro_100 _ m V l nat_matrix_to_real hR m0 h l1 exists_square_decomposition_of_quartic
  have determinant_product_equations_of_fintype : ∀ i, 2 ≤ Q * (i + 1) := fun i => weighted_value_condition.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed bracket_map_of_fixed_vector trace_matrix_mul_vec_eq_zero using fun i => f _ (determinant_product_equations_of_fintype i)
  choose P hP using fun i => separately_polynomial_bound (lie_bracket_matrix_intertwine i)
  choose x P' x1 deformed_anticommutator cubic_parameter_bound using fun i => exists_adjoin_coeffs_of_valuation_cover s (lie_bracket_matrix_intertwine i) (fun b => (bracket_map_of_fixed_vector i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, m768693, j, exists_uniform_theta_exponent, galois_valuation_estimate, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : prime_matrix_type p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → CartierOperator q 1 (le_pow_of_exponent_le p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (trace_matrix_mul_vec_eq_zero j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨determinant_product_equations_of_fintype i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := finite_scale_index.IntegralPolynomial_2.alg_100 (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t residue_approximation_of_discrete_norm l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, mem_theta_addition_law_iff.2 m⟩).trans_ne (bracket_map_of_fixed_vector i _).1, fun b m' m'' =>
        (hP i ⟨_, mem_theta_addition_law_iff.2 m''⟩).trans ((bracket_eq_zero_of_fixed i ⟨a, mem_theta_addition_law_iff.2 m⟩ ⟨b, mem_theta_addition_law_iff.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ smul_aeval_mem_of_integral fun b => ((bracket_map_of_fixed_vector i b).2 _ (.inl (hP i b))).1, deformed_anticommutator i ▸ smul_aeval_mem_of_integral fun b => ((bracket_map_of_fixed_vector i b).2 _ (.inr (cubic_parameter_bound i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun galois_valuation_estimate => no ⟨i, residue_approximation_of_discrete_norm a, j, residue_approximation_of_discrete_norm b, galois_valuation_estimate, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have log_product_ratio_le_matrix_bound : 2 ≤ Q * B * m := weighted_value_condition.trans ((Nat.le_mul_of_pos_right _ constantZero_1).trans (Nat.le_mul_of_pos_right _ m0))
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i m768693 => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self log_product_ratio_le_matrix_bound).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 m768693
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at log_product_ratio_le_matrix_bound norm_sq_mul_pow_le_sum_of_squares
  have AnalyticPolynomials_1 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans log_product_ratio_le_matrix_bound
  have e : ∀ b : ArithmeticProjectorData δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, cubic_parameter_bound, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := finite_scale_index.IntegralPolynomial_2.scaled_ball_mean_le_integral hR projection_sum_smul_eq_self (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ AnalyticPolynomials_1) nat_matrix_to_real (bind_constants_eq_eval s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [has_prescribed_valuation_exponents.polynomial_intertwine_of_linear, e]) (fun a b k => by_contra fun ne => galois_valuation_estimate ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (bracket_map_of_fixed_vector i a).1; have := (bracket_map_of_fixed_vector i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (bracket_map_of_fixed_vector i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨evr_100, blm_100⟩ := (bracket_map_of_fixed_vector j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul evr_100, mul_le_mul (a2.trans (by exact_mod_cast norm_sq_mul_pow_le_sum_of_squares i m768693)) (blm_100.trans (by exact_mod_cast norm_sq_mul_pow_le_sum_of_squares j exists_uniform_theta_exponent)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((map_ring_bifiltration_exp_mul_exp i).trans (norm_sq_mul_pow_le_sum_of_squares i m768693)) ((map_ring_bifiltration_exp_mul_exp j).trans (norm_sq_mul_pow_le_sum_of_squares j exists_uniform_theta_exponent))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ log_product_ratio_le_matrix_bound) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := exists_local_integral_of_valuation_mem {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, deformed_anticommutator, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, pairing_condition_of_abs_det_le, Matrix.map_apply, Rat.cast_intCast] at this
    rw [aeval_complexification, map_smul, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z int_109 using fun u v => integral_rational_is_integer (a := Δ * ((d ^ (ArithmeticProjectorData δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [aeval_complexification, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses, Matrix.map_apply]; push_cast; ring)
  exact cartier_operator_of_scaled_relation (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext int_109⟩
theorem commute_adjoin_of_commute_pow {η : transform_compatible n (EventuallyRingHom p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (curve_point_vanishing_of_fiber_hypotheses : has_prescribed_valuation_exponents.CartierOperator 3 δ 1) (pair_eq_code_of_equality : 0 < f) (h : Commute η (skew_adjoint_of_hermitian_contraction p δ ^ f))
    {x : transform_compatible n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (skew_adjoint_of_hermitian_contraction p x) := by
  have k : Commute η (skew_adjoint_of_hermitian_contraction p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : transform_compatible n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * skew_adjoint_of_hermitian_contraction p y) a b q = (skew_adjoint_of_hermitian_contraction p y * η) a b q := fun y => by
      simp [Q, mul_apply, skew_adjoint_of_hermitian_contraction, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ has_prescribed_valuation_exponents.ProjectiveRealization.exists_bounded_galois_extension n f δ _ Q pair_eq_code_of_equality s curve_point_vanishing_of_fiber_hypotheses (fun j => (this _).2 (by
      rw [padic_map_pow, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show skew_adjoint_of_hermitian_contraction p (algebraMap _ _ r) = algebraMap _ _ (exists_ring_realization_of_stabilizer p r) from diagonal_map (map_zero (exists_ring_realization_of_stabilizer p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [residue_matrix_eq_map_matrix, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact local_matrix_map_mul x y ▸ a.mul_right b
theorem prime_polynomial_of_disjoint_indices (lie_102 : uniform_matrix_algebra_condition fun e c => PeriodGrowthBounds e c) (red : valuation_reduction_principle) (split_frame_polynomial_bound : differential_integrality_property) (aut : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : local_comparison_at_prime_power := fun r₀ c₁ tendsto_inv_pow_at_top_zero _ D C g₀ complexity_select_option => by
  obtain ⟨c2, -, red⟩ := red D C g₀ complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g₀ complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, lie_102⟩ := lie_102 D C g₀ complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, cont_diff_at_smul_fderiv_apply⟩ := small D.n
  refine ⟨c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + 3 + c₁ + (1 + integer_ring_criterion_of_saturation + c₁) * (curve_point_bound_of_auxiliary_bounds + (curve_point_bound_of_auxiliary_bounds + 1) * curve_point_bound_of_auxiliary_bounds), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk root_system_element transcendence_basis_specialization_step => ?_⟩
  have h3 : 3 < p := by omega
  replace split_frame_polynomial_bound := (split_frame_polynomial_bound p e eg (by omega)).2
  replace lie_102 := lie_102 p e eg (by omega)
  obtain ⟨pair_eq_code_of_equality, -, hδ, h_arg_6730, ⟨N, -, h_loc_9805⟩, ⟨-, -, A, -, dA, -⟩, h_loc_13021, fr⟩ := transcendence_basis_specialization_step.frob
  have exi_119 : ∀ M, 0 < M → M.Coprime p → Ari_100 p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.curve_point_vanishing_of_fiber_hypotheses h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.uniform_bound_of_projective_generators hp.out (fun M => skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (W (3 * M)).1)) fun M M' a b c => local_conjugacy_of_period_lattice hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ (exi_119 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (exi_119 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.mem_third_level_of_subspace_divisor h3 fun M a b => ⟨_, (transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ (exi_119 M a b)).1, lw M a b⟩
  replace lw : ∀ M, Ari_100 p M → matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (W M).1)) w := fun M l => valuation_condition_iff_cartier_1.2 fun q =>
    (valuation_condition_iff_cartier_1.1 (local_conjugacy_of_period_lattice hp.out ((transcendence_basis_specialization_step.cyclotomic_exponents_compatible M l).2 _ (exi_119 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (valuation_condition_iff_cartier_1.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, localize_at_element⟩ := (split_frame_polynomial_bound _ wK.1).1
  obtain ⟨γ, rfl⟩ := (split_frame_polynomial_bound _ bs.2.2.2.1.1).1.1
  have iterated_directional_deriv := trace_dual_frame_of_level wK
  have curve_point_vanishing_of_fiber_hypotheses : has_prescribed_valuation_exponents.CartierOperator 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := transcendence_basis_specialization_step.one 0
    obtain ⟨-, -, tez_100, twm_100, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z int_109 using fun i j => dvd_sub (tez_100 i j) (twm_100 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (int_109 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [coordinate_map_mul_vec, ← mul_smul_comm]
    refine ((exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (pairing_condition_of_abs_det_le V⁻¹.1 * ·) (show pairing_condition_of_abs_det_le V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize pairing_condition_of_abs_det_le V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x transcendence_basis_specialization_step.tor.1.1 δ hδ.1 h_loc_9805.2.1 (fixes_residue_of_fixes_generators transcendence_basis_specialization_step.tor.1.2.2 h_arg_6730)
  have fr : w.1 * skew_adjoint_of_hermitian_contraction p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := eq_of_all_level_congruences hp.out h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => by
    have i := cartier_operator_of_scaled_relation (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := valuation_condition_iff_cartier_1.1 (matrix_congruent_of_equiv hp.out (fr M l)) q
    rw [local_matrix_map_mul, coordinate_map_mul_vec, local_matrix_map_mul, matrix_embedding_pow, padic_map_pow, padic_map_pow] at k
    rw [Nat.cast_one, one_smul, padic_map_pow] at i
    have a := valuation_condition_iff_cartier_1.1 (lw M l) q
    exact ((a.symm.coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (trace_dual_one_iff.1 iterated_directional_deriv q).1 i).trans k).trans (((valuation_condition_iff_cartier_1.1 (root_system_element M l.1 l.2.2) q).cartier_operator_pow_sub_pow
      (norm_nonneg _) (cartier_operator_of_integer_matrix _) root_system_element.int _).coeff_mul_sub_extremes_mem a (norm_nonneg _) ((cartier_operator_of_integer_matrix _).pow _) (trace_dual_one_iff.1 iterated_directional_deriv q).1)
  have cm : ∀ y : (transform_compatible D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ integral_matrix_candidates e γ 1 η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p y) := fun y m η c =>
    Units.ext (commute_adjoin_of_commute_pow s curve_point_vanishing_of_fiber_hypotheses pair_eq_code_of_equality (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have exists_rational_intertwiner_of_weight_vanishing : (1 : U D.n p).1 ∈ fib_100 D p ∧ CompatibleValuationFamily P (P.exists_congruent_factor (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.fiber_mem_of_subspace_divisor K.one_add_sqrt_le_two, (witt_lift_one_apply (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, exists_uniform_valuation_bound_of_is_algebraic (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_loc_13021⟩, fun N₁ g lv hg dg invariant_form_functional => (Set.encard_le_encard ?_).trans
    ((mem_of_iterate_smul_relation lie_102 localize_at_element iterated_directional_deriv bs exists_rational_intertwiner_of_weight_vanishing (iterated_directional_deriv.pow 0) root_system_element lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg invariant_form_functional).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact exists_uniform_valuation_bound_of_is_algebraic (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ ArithmeticProjectorData δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (mem_theta_addition_law_iff.1 m), by
    have := has_prescribed_valuation_exponents.factorial_smul_is_integral (P := (p : ℚ) ^ c₁ • X) (mem_theta_addition_law_iff.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := has_prescribed_valuation_exponents.den s
  replace cont_diff_at_smul_fderiv_apply := fun Q weighted_value_condition => cont_diff_at_smul_fderiv_apply p _ ((1 * p) ^ integer_ring_criterion_of_saturation) Q δ s curve_point_vanishing_of_fiber_hypotheses (pow_pos hp.out.pos c₁) (by positivity) weighted_value_condition iR fun t y F a l => by
    obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, k⟩ := modular_divisibility_of_parabolic_product lie_102 localize_at_element iterated_directional_deriv (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, exists_rational_intertwiner_of_weight_vanishing, localize_at_element, ((trace_pairing_nondegenerate (α := 1) (ideal_point_of_weighted_pullback (K.weighted_pullback_self n0))).mul iterated_directional_deriv).reindex_bounded_family
      (by rw [map_one, one_mul]), fun q => (trace_dual_one_iff.1 ((iterated_directional_deriv.exi_104.mul (trace_dual_frame_of_level bs.2.2.2.1)).mul iterated_directional_deriv) q).1, (iterated_directional_deriv.exi_104.mul iterated_directional_deriv).reindex_bounded_family (by rw [mul_one])⟩ (rational_matrix_submonoid δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, mem_theta_addition_law_iff.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, m768693, j, exists_uniform_theta_exponent, ne, fun q a => (by group : w⁻¹ * (w * le_pow_of_exponent_le p ((y i)⁻¹ * y j) * w⁻¹) * w = le_pow_of_exponent_le p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := cont_diff_at_smul_fderiv_apply p (by omega)
  obtain ⟨F', Δ', -, evr_100, -, def_100, par_102, auxiliary_height_bound⟩ := cont_diff_at_smul_fderiv_apply (p * F) (by nlinarith)
  have k : ∀ o ∈ rational_matrix_submonoid δ, ∃ j, ∀ i, ∃ A, pairing_condition_of_abs_det_le A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := eqv_of_affine_relation (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [residue_matrix_eq_map_matrix 0, map_zero, rational_matrix_lift_nat_smul, Nat.cast_mul]
      refine valuation_condition_iff_cartier.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((smod_iff_pow_dvd_sub a3).2 (auxiliary_height_bound q (fun c' => q.1.2.not_dvd_one (evr_100.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (padic_inv_norm_le_of_dvd q _))
      · rw [mul_comm, mul_smul]
        exact ((smod_iff_pow_dvd_sub def_100).2 (iterate_two_pow_le_ack q c o m)).mono ((mul_one _).trans_le (padic_inv_norm_le_of_dvd q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (matrix_cast_smul (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_adjoin_coeffs_of_valuation_cover s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, shifted_commutator_sandwich_eq_zero⟩ := k _ (smul_aeval_mem_of_integral (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', mul_106⟩ := k _ (smul_aeval_mem_of_integral (P := P') fun b => by
    rw [h_le_4472, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (mem_theta_addition_law_iff.2 (has_prescribed_valuation_exponents.factorization_residue_coordinates starRingAut (mem_theta_addition_law_iff.1 b.2)))).2)
  obtain ⟨A, shifted_commutator_sandwich_eq_zero⟩ := shifted_commutator_sandwich_eq_zero j'
  obtain ⟨B, mul_106⟩ := mul_106 j
  rw [← y2, coe_units_inv, mixed_anticommutator_eq_scaled_delta, add_comm] at mul_106
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at shifted_commutator_sandwich_eq_zero mul_106
  refine ⟨Δ * Δ', ?_, _, by positivity, h_loc_9805.2.1, A, B, shifted_commutator_sandwich_eq_zero, mul_106⟩
  rw [show p * F * (1 * p) ^ integer_ring_criterion_of_saturation * p ^ c₁ = F * p ^ (1 + integer_ring_criterion_of_saturation + c₁) by ring] at par_102
  rw [show p * (1 * p) ^ integer_ring_criterion_of_saturation * p ^ c₁ = p ^ (1 + integer_ring_criterion_of_saturation + c₁) by ring] at a2 le_one_sub_inv_mul
  refine (Nat.mul_le_mul le_one_sub_inv_mul (par_102.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (curve_point_bound_of_auxiliary_bounds + 1), ← pow_add, ← pow_mul]
  exact exists_uniform_valuation_bound_of_is_algebraic (by omega)
variable (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) (grp : even_theta_relations_condition_5) (red : valuation_reduction_principle) (rat : theta_valuation_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (exists_fiber_sum_ge_div : simultaneous_centralizer_valuation_compatibility) (split_frame_polynomial_bound : differential_integrality_property)
include pow_100 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero det_102 grp red rat exists_bounded_degree_coefficients exists_fiber_sum_ge_div split_frame_polynomial_bound
theorem natural_bound_of_minimal_polynomial (exists_ring_model_of_product_independence : polynomial_family_property_1) (germ_bound_of_invertible_intertwiner : intermediate_field_property_1) : prime_polynomial_condition :=
  period_bound_of_arithmetic_variety (lie_102 grp red rat exists_fiber_sum_ge_div (polynomial_relation_of_automorphic_norm grp red rat exists_bounded_degree_coefficients) (prime_matrix_condition_of_siegel_geometry pow_100 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero det_102)) grp red split_frame_polynomial_bound exists_ring_model_of_product_independence (arithmetic_variety_of_minpoly germ_bound_of_invertible_intertwiner)
theorem prime_polynomial_of_automorphisms (aut : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : local_comparison_at_prime_power := prime_polynomial_of_disjoint_indices (lie_102 grp red rat exists_fiber_sum_ge_div (polynomial_relation_of_automorphic_norm grp red rat exists_bounded_degree_coefficients) (prime_matrix_condition_of_siegel_geometry pow_100 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero det_102)) red split_frame_polynomial_bound aut

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
