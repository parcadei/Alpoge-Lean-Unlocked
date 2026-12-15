import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.RationalSymplecticTransport_M56999
import P.AnalyticAtLinearApplyOfLocalSum_M96908
import P.ReductionNeZeroOfEven_M89814

namespace TupleClosureAxioms.H

open Matrix Complex Filter Topology ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem weighted_pullback_comp {k k' : ℝ} {F G : V ν → ℂ} (h : DifferentiablePointGerm Ω k F) (h' : DifferentiablePointGerm Ω k' G) :
    DifferentiablePointGerm Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, determinant_product_equations_add]; ring⟩

theorem operator_commutation (a b : V ν) (F) : trdeg_of_independent_coordinate_polynomials 1 a (trdeg_of_independent_coordinate_polynomials 1 b F) = ex (2 * sym b a) • trdeg_of_independent_coordinate_polynomials 1 b (trdeg_of_independent_coordinate_polynomials 1 a F) := by
  rw [period_uniformization_comp, period_uniformization_comp, smul_smul, ← determinant_product_equations_add, sym_skew a, add_comm a]
  congr 2
  push_cast
  ring

theorem orbit_approximation_even_scale {K : ℕ} (s : Adj_101 Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : DifferentiablePointGerm Ω K F)
    (h₃ : ∀ l, trdeg_of_independent_coordinate_polynomials K (exists_kernel_vector_or_bounded_multiplier l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    Adj_101 ((K : ℂ) • Ω) ∧ ∀ b : FiniteRelationWitnesses ν K, ∃ c : ℂ, P b G = c • trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have com_109 : (K : ℝ) ≠ 0 := NeZero.ne _
  have shifted_commutator_sandwich_eq_zero : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : Adj_101 ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [trdeg_of_independent_coordinate_polynomials]
    congr 2
    · simp only [sym, exists_kernel_vector_or_bounded_multiplier, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [exists_kernel_vector_or_bounded_multiplier, mul_add, com_109]
  have g : DifferentiablePointGerm ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : eve_101 ((K : ℂ) • Ω) y = (K : ℂ) • eve_101 Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [eve_101, valuation_estimate_smul, smul_mulVec, smul_smul, shifted_commutator_sandwich_eq_zero]
    simp only [hG, f₂, this, inv_smul_smul₀ shifted_commutator_sandwich_eq_zero, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (exists_smul_translate_of_periodic s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [exists_kernel_vector_or_bounded_multiplier]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, theta_series_translation]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, valuation_polynomial_smul, valuation_polynomial_smul, operator_commutation, p, sym_lattice_embedding, ofReal_intCast, ex_even_int, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, theta_series_translation]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, valuation_polynomial_smul, valuation_polynomial_smul, operator_commutation, p', sym_lattice_embedding, ofReal_intCast, ex_even_int, one_smul]
  conv_lhs at q' => rw [hc, valuation_polynomial_smul, operator_commutation, s'.lattice_action_eq_sign_smul, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := exists_int_of_ex_two_mul_eq_one (r := sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [lattice_embedding_basis] at hj
  simp only [sym, field_range_le_of_ratios_generate, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem exists_invariant_nonvanishing_polynomial (s : Adj_101 Ω) (k : ℕ) : ∃ F, DifferentiablePointGerm Ω (2 * k : ℕ) F ∧
    (∀ l, trdeg_of_independent_coordinate_polynomials (2 * k : ℕ) (exists_kernel_vector_or_bounded_multiplier l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.automorphic_norm_ne_zero
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [ex_zero_2]⟩,
      fun l => funext fun a => by simp [trdeg_of_independent_coordinate_polynomials, ex_zero_2], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (trdeg_of_independent_coordinate_polynomials 1 u (EvenAutomorphicFunctionConditions Ω) * trdeg_of_independent_coordinate_polynomials 1 (-u) (EvenAutomorphicFunctionConditions Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert weighted_pullback_comp a (weighted_pullback_comp (s.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials s u) (s.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (operator_commutation (exists_kernel_vector_or_bounded_multiplier l) u (EvenAutomorphicFunctionConditions Ω)) y
      have e₂ := congrFun (operator_commutation (exists_kernel_vector_or_bounded_multiplier l) (-u) (EvenAutomorphicFunctionConditions Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.lattice_action_eq_sign_smul, valuation_polynomial_smul, smul_smul, Pi.smul_apply, smul_eq_mul, trdeg_of_independent_coordinate_polynomials] at e₁ e₂
      rw [trdeg_of_independent_coordinate_polynomials] at e₃
      have e₄ : ex (2 * sym u (exists_kernel_vector_or_bounded_multiplier l)) * ex (2 * sym (-u) (exists_kernel_vector_or_bounded_multiplier l)) = 1 := by
        rw [← determinant_product_equations_add, sym_neg_left, ← ex_zero_2]
        congr 1
        push_cast
        ring
      rw [trdeg_of_independent_coordinate_polynomials, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (exists_kernel_vector_or_bounded_multiplier l) y = ((2 * k : ℕ) : ℝ) * sym (exists_kernel_vector_or_bounded_multiplier l) y +
        (((1 : ℝ) : ℂ) * sym (exists_kernel_vector_or_bounded_multiplier l) y + (1 : ℝ) * sym (exists_kernel_vector_or_bounded_multiplier l) y) by push_cast; ring, determinant_product_equations_add, determinant_product_equations_add]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, neg_one_zpow_mul_self, one_mul, one_mul]
    · simpa [trdeg_of_independent_coordinate_polynomials, c, ex_pow_succ_ne_zero, automorphic_norm_neg] using hu

theorem eq_zero_of_torsion_vanishing (s : Adj_101 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : DifferentiablePointGerm Ω (2 * k : ℕ) F) (h₃ : ∀ l, trdeg_of_independent_coordinate_polynomials (2 * k : ℕ) (exists_kernel_vector_or_bounded_multiplier l) F = F)
    (h₄ : ∀ a, valuation_neighborhood_condition m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := exists_invariant_nonvanishing_polynomial s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have com_109 : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (FiniteRelationWitnesses ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_relation_operators (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, com_109] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (orbit_approximation_even_scale s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : FiniteRelationWitnesses ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → EvenAutomorphicFunctionConditions ((K : ℂ) • Ω) (field_range_le_of_ratios_generate b') = 0 :=
    fun b' q' => by
      have := congrFun p (field_range_le_of_ratios_generate b' - field_range_le_of_ratios_generate b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, trdeg_of_independent_coordinate_polynomials, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [field_range_le_of_ratios_generate, exists_kernel_vector_or_bounded_multiplier, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, trdeg_of_independent_coordinate_polynomials, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [ex_pow_succ_ne_zero, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (sum_relation_operators (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (orbit_approximation_even_scale s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, trdeg_of_independent_coordinate_polynomials, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem analytic_weierstrass_parameters (s : Adj_101 Ω) : AnalyticOnNhd ℂ (weierstrass_root_parameters 2 Ω) Set.univ :=
  differentiable_period_family (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem weierstrass_parameters_scale (s : Adj_101 Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ weierstrass_root_parameters 2 Ω (eve_101 Ω a) = c • exi_110 2 Ω a :=
  ⟨_, inv_ne_zero (ex_pow_succ_ne_zero _), by rw [s.four_tuple_congr, inv_smul_smul₀ (ex_pow_succ_ne_zero _)]⟩

theorem weierstrass_parameter_ne_zero (s : Adj_101 Ω) (z) : weierstrass_root_parameters 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := weierstrass_parameters_scale s a
  rw [hP, q]
  exact smul_ne_zero p (s.reduction_ne_zero_of_even even_two two_ne_zero a)

theorem weighted_pullback_self_iff (s : Adj_101 Ω) {z w} :
    (∃ c : ℂ, weierstrass_root_parameters 2 Ω z = c • weierstrass_root_parameters 2 Ω w) ↔ ∃ l, z = w + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) := by
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := weierstrass_parameters_scale s a
  obtain ⟨c', p', q'⟩ := weierstrass_parameters_scale s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.has_lattice_difference_of_proportional (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, scale_estimate_add],
    fun ⟨l, e⟩ => ?_⟩
  rw [← scale_estimate_add, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.even_theta_lattice_translate even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem exists_compact_period_representatives (s : Adj_101 Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) := by
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]

theorem comap_height_lattice_bound (s : Adj_101 Ω) {d : ℕ} {Q : MvPolynomial (FiniteRelationWitnesses ν 2) ℂ} (h : Q.IsHomogeneous d) :
    DifferentiablePointGerm Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (exi_110 2 Ω a) Q) ∧ ∀ l,
      trdeg_of_independent_coordinate_polynomials (2 * (2 * d) : ℕ) (exists_kernel_vector_or_bounded_multiplier l) (fun a => MvPolynomial.eval (exi_110 2 Ω a) Q) =
        fun a => MvPolynomial.eval (exi_110 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (weierstrass_root_parameters 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (analytic_weierstrass_parameters s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.four_tuple_congr, Adj_101.eval_smul_of_homogeneous h, p]
    congr 2
    push_cast
    ring
  · rw [trdeg_of_independent_coordinate_polynomials, s.even_theta_lattice_translate even_two, Adj_101.eval_smul_of_homogeneous h, p, ← mul_assoc, ← determinant_product_equations_add, sym_skew a]
    convert one_mul _
    rw [← ex_zero_2]
    congr 1
    push_cast
    ring

end TupleClosureAxioms.H
