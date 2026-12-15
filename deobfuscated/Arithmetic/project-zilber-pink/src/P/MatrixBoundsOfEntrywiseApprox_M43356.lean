import P.WeightedIrreducibilityBounds_M79516
import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.ExistsFractionOfAdjoinEq_M67010

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K Filter
open MvPolynomial hiding funext
open multivariate_polynomial_analytic_hypothesis (Pad_200 Eqv pairing_condition_of_abs_det_le CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open analytic_on_complex_ball.P (intertwining_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d d' M k κ j : ℕ} {α β : transform_compatible D.n ℚ} {f g : complex_coordinate_condition D.n ℝ → ℂ} {x : complex_coordinate_condition D.n ℝ}

theorem mab_100 (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d β) {A B : transform_compatible D.n ℤ} (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) (b : pairing_condition_of_abs_det_le B = (d : ℚ) • β)
    (c : ConjugatePeriodLattice (M * d ^ 2) A B) : ∃ γ ∈ D.norm_kronecker_eq_mul M, α = inv_height_bound_iff_mul_mem γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : transform_compatible D.n ℚ} {A B : transform_compatible D.n ℤ}, WeightedPullbackData D D d β → pairing_condition_of_abs_det_le A = (d : ℚ) • α → pairing_condition_of_abs_det_le B = (d : ℚ) • β → ConjugatePeriodLattice (M * d ^ 2) A B →
      ∃ Z : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.2
    choose Z int_109 using c
    have e : α = β + ((M : ℚ) * d) • pairing_condition_of_abs_det_le (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, pairing_condition_of_abs_det_le, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, mul_inv_eq_one_of_weighted_pullback h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (pairing_condition_of_abs_det_le (of Z) * pairing_condition_of_abs_det_le B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := transformation_condition_of_mem (weighted_pullback_comp h (exists_left_inverse_pullback h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (mul_inv_eq_one_of_weighted_pullback h')]))
  exact ⟨γ, mem_congruence_image_iff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show inv_height_bound_iff_mul_mem γ = _ from (congrArg pairing_condition_of_abs_det_le g2).trans e, mul_assoc, inv_mul_of_weighted_pullback h', mul_one]⟩
theorem exists_theta_addition_numerator (S : Set (transform_compatible D.n ℚ)) (N : ℕ) (is_compatible_lie_extension : 0 < N) (A : transform_compatible D.n ℚ → transform_compatible D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, ConjugatePeriodLattice N (A α) (A β) → ∃ γ ∈ D.norm_kronecker_eq_mul M, α = inv_height_bound_iff_mul_mem γ * β) : ∃ T : Finset (transform_compatible D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.norm_kronecker_eq_mul M, α = inv_height_bound_iff_mul_mem γ * β := by
  classical
  have : NeZero N := ⟨is_compatible_lie_extension.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.norm_kronecker_eq_mul M, α.1 = inv_height_bound_iff_mul_mem γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show inv_height_bound_iff_mul_mem 1 = 1 from L.matrix_lift_one, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (L.lift_mul_inv_and_inv_mul γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', matrix_cast_mul_1, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem analytic_polynomial_bound_holds : bounded_finite_place_representatives := fun D d M m => by
  have ch : ∀ d, ∃ A : transform_compatible D.n ℚ → transform_compatible D.n ℤ, ∀ α, WeightedPullbackData D D d α → pairing_condition_of_abs_det_le (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : WeightedPullbackData D D d α) => (weighted_pullback_self_iff.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (exists_theta_addition_numerator {α | WeightedPullbackData D D d α} (M * d ^ 2) (by positivity) A fun α a β b => mab_100 a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine exists_theta_addition_numerator _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => mab_100 a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := eqv_of_affine_relation m (valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 e q).trans (valuation_condition_iff_cartier_1.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have spe_100 := congrFun (congrFun (h α a) r) s
  have finite_prime_condition_of_max_valuation_diff := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, pairing_condition_of_abs_det_le, map_apply, smul_eq_mul] at e1 spe_100 finite_prime_condition_of_max_valuation_diff ⊢
  push_cast at spe_100 finite_prime_condition_of_max_valuation_diff ⊢
  linear_combination (p : ℚ) ^ i * (spe_100 - finite_prime_condition_of_max_valuation_diff) + p ^ j * e1

theorem ordered_family_iso_of_weighted_pullback (h : WeightedPullbackData D D d α) : D.OrderedFamilyIso D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_inv_eq_one_of_weighted_pullback h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem automorphy_factor_of_weighted_pullback (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h : WeightedPullbackData D D d α) (m : x ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ≠ 0 ∧
    ∀ β, D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (β * α)) x = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) (trdeg_of_independent_coordinate_polynomials α x) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x := by
  have a : N.ProductFieldAutomorphism D (exists_positive_trace_ratio α) := ⟨isUnit_det_of_right_inverse (B := exists_positive_trace_ratio α⁻¹) (by rw [← L.matrix_transform_mul_1, mul_inv_eq_one_of_weighted_pullback h, L.trace_ratio_one]),
    L.hom_intertwines_ad h.2.1⟩
  have := (cn D).1 _ (fib_100.Ab.product_automorphism_of_real a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (exists_positive_trace_ratio α).map Complex.ofReal = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => matrix_lift_mul_2 β α ▸ this.2.1 _⟩
def sq_le_sum_norm_pow_sq (k : ℕ) (α : transform_compatible D.n ℚ) (f : complex_coordinate_condition D.n ℝ → ℂ) (x : complex_coordinate_condition D.n ℝ) : ℂ := f (trdeg_of_independent_coordinate_polynomials α x) / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k
theorem weighted_transform_composition (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h : WeightedPullbackData D D d α) (m : x ∈ D.X) : sq_le_sum_norm_pow_sq k β f (trdeg_of_independent_coordinate_polynomials α x) = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k * sq_le_sum_norm_pow_sq k (β * α) f x := by
  rw [sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, (automorphy_factor_of_weighted_pullback cn h m).2, action_iff_mul_action, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (automorphy_factor_of_weighted_pullback cn h m).1)]
theorem weighted_pullback_invariant (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (a : D.OrthogonalTripotentDecomposition M k f) {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul M) (h : WeightedPullbackData D D d α) (m : x ∈ D.X) :
    sq_le_sum_norm_pow_sq k (inv_height_bound_iff_mul_mem γ * α) f x = sq_le_sum_norm_pow_sq k α f x := by
  rw [sq_le_sum_norm_pow_sq, sq_le_sum_norm_pow_sq, (automorphy_factor_of_weighted_pullback cn h m).2, action_iff_mul_action, matrix_action_eq_arithmetic_action, a.2 γ g (trdeg_of_independent_coordinate_polynomials α x) (h.2.1.2 x m), mul_pow, ← complex_matrix_eq_int_cast,
    mul_div_mul_left _ _ (pow_ne_zero _ (automorphy_factor_of_weighted_pullback cn (exists_intertwining_congruence_element g) (x := trdeg_of_independent_coordinate_polynomials α x) (h.2.1.2 x m)).1)]
theorem tripotent_decomposition_mul (a : D.OrthogonalTripotentDecomposition M k f) (b : D.OrthogonalTripotentDecomposition M κ g) : D.OrthogonalTripotentDecomposition M (k + κ) fun x => f x * g x :=
  ⟨(intertwining_condition D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem orthogonal_decomposition_pow (a : D.OrthogonalTripotentDecomposition M k f) (n : ℕ) : D.OrthogonalTripotentDecomposition M (k * n) fun x => f x ^ n :=
  ⟨(intertwining_condition D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem orthogonal_decomposition_of_dvd {M' : ℕ} (a : D.OrthogonalTripotentDecomposition M k f) (h : M ∣ M') : D.OrthogonalTripotentDecomposition M' k f := ⟨a.1, fun γ c => a.2 γ (generated_le_of_subset h c)⟩
theorem differential_height_coordinate {ι : Type} {θ : complex_coordinate_condition D.n ℝ → ι → ℂ} (w : RationalBoxApproximation.DifferentialHeightData D M θ k) (i : ι) : D.OrthogonalTripotentDecomposition M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : Pad_200 p)
theorem theta_value_le_factorial_bound (x : complex_coordinate_condition D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ sum_sq_norm_inner_matrix_mul_vec_eq C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem coordinate_bound_pos_and_attained (m : x ∈ D.X) : 0 < sum_sq_norm_inner_matrix_mul_vec_eq C v x ∧ ∃ i, sum_sq_norm_inner_matrix_mul_vec_eq C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (theta_value_le_factorial_bound v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem exists_inverse_matrix (w : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    CommonFormallyEtaleHypersurfaceChart C v M κ f ↔ D.OrthogonalTripotentDecomposition M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.norm_kronecker_eq_mul M) y m => (funext fun i => (w i).2 γ (generated_le_of_subset h3 g) y m :
    C.θ 3 (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem valuation_eval_le_coeff_sum_mul_pow {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem exists_invariant_restriction_space (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (m : 0 < M) (a : D.OrthogonalTripotentDecomposition M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, F = D.X.restrict (sq_le_sum_norm_pow_sq k (inv_height_bound_iff_mul_mem γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.affine_pullback_mem, F = D.X.restrict F' ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, D.X.restrict (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (analytic_polynomial_bound_holds D 1 M m).1
  have group_action_of_lie_data : {F | ∃ γ ∈ D.norm_kronecker_eq_mul 3, F = D.X.restrict (sq_le_sum_norm_pow_sq k (inv_height_bound_iff_mul_mem γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (sq_le_sum_norm_pow_sq k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (exists_intertwining_congruence_element g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (weighted_pullback_invariant cn a (inv_mem c) (exists_intertwining_congruence_element g) x.2)⟩
      rw [e, ← mul_assoc, show inv_height_bound_iff_mul_mem δ⁻¹ * inv_height_bound_iff_mul_mem δ = 1 from (L.lift_mul_inv_and_inv_mul δ).2, one_mul]
      rfl)
  refine ⟨group_action_of_lie_data.toFinset, fun F => group_action_of_lie_data.mem_toFinset, group_action_of_lie_data.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = sq_le_sum_norm_pow_sq k (inv_height_bound_iff_mul_mem 1) f x
    rw [sq_le_sum_norm_pow_sq, show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from L.matrix_lift_one, trace_one_ne_zero_of_finite_extension, transform_single_one, analytic_on_complex_ball.P.automorphy_factor_one cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := group_action_of_lie_data.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (ordered_family_iso_of_weighted_pullback (exists_intertwining_congruence_element g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => group_action_of_lie_data.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show sq_le_sum_norm_pow_sq k (inv_height_bound_iff_mul_mem γ) f (arithmeticAction_1 δ x) / D.automorphy_factor_pow_ne_zero_and_continuous (δ.1.map Int.cast) x ^ k = _
  rw [← matrix_action_eq_arithmetic_action, weighted_transform_composition cn (exists_intertwining_congruence_element c) x.2, ← complex_matrix_eq_int_cast, mul_div_cancel_left₀ _ (pow_ne_zero _ (automorphy_factor_of_weighted_pullback cn (exists_intertwining_congruence_element c) x.2).1), matrix_cast_mul_1]
  rfl
theorem derivation_coordinate_valuation (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (m : 0 < M) (a : D.OrthogonalTripotentDecomposition M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := exists_invariant_restriction_space cn sl m a
  obtain ⟨P, p1, -, p2, projection_eq_of_bracket_eq_zero⟩ := auxiliary_polynomial_substitution_1 D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (coordinate_bound_pos_and_attained v h).1 κ).le)
  have z := (projection_eq_of_bracket_eq_zero ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (coordinate_bound_pos_and_attained (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := valuation_eval_le_coeff_sum_mul_pow v (p2 e) (theta_value_le_factorial_bound v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end finite_scale_index.PadicLieComparison.Q
