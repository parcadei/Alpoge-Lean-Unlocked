import P.MatrixBoundsOfEntrywiseApprox_M43356

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix hiding inv_zpow
open finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K Filter
open MvPolynomial hiding funext
open multivariate_polynomial_analytic_hypothesis (Pad_200 Eqv pairing_condition_of_abs_det_le CommonFormallyEtaleHypersurfaceChart sum_sq_norm_inner_matrix_mul_vec_eq valuation_neighborhood_condition)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open analytic_on_complex_ball.P (intertwining_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d M k κ j : ℕ} {α β : transform_compatible D.n ℚ} {f : complex_coordinate_condition D.n ℝ → ℂ} {x : complex_coordinate_condition D.n ℝ}

theorem etale_multiplicity_eq_mul (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) : substitution_valuation_extension_condition := by
  intro D C p v k M w m h3
  have b := (C.base M m h3).1
  obtain ⟨k', com_109, w'⟩ := b.full
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.hp.1.ne_zero
  have sc : ∀ κ f, D.OrthogonalTripotentDecomposition M (k * κ) f → ∀ᶠ j : ℕ in atTop, CommonFormallyEtaleHypersurfaceChart C v M κ ((p : ℂ) ^ j • f) := fun κ f a =>
    (derivation_coordinate_valuation v cn sl auxiliary_polynomial_substitution_1 w m a).mono fun j h => (exists_inverse_matrix v (differential_height_coordinate w) h3).2 ⟨⟨(intertwining_condition D).smul_mem a.1 _, fun γ c y q => by
      simp only [Pi.smul_apply, a.2 γ c y q, smul_eq_mul]; ring⟩, fun y q => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, v.hp.2, inv_pow, inv_mul_le_iff₀
          (pow_pos (Nat.cast_pos.2 v.hp.1.pos) j)]
        exact h y q⟩
  refine ⟨fun κ f => ⟨fun a => ((exists_inverse_matrix v (differential_height_coordinate w) h3).1 a).1, fun a => (sc κ f a).exists.elim fun j h =>
    ⟨_, pow_ne_zero j p0, h⟩⟩, fun y q => ?_, fun S c y q n => ?_, fun u κ f i hu a => ⟨fun y c => (hu _).2 ?_,
      fun y₀ q n => ?_⟩⟩
  · obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y q)
    obtain ⟨j, h⟩ := (eventually_all.2 fun a => sc k' _ ((congrArg (D.OrthogonalTripotentDecomposition M · _) (by
      rw [← Nat.mul_succ, Nat.succ_pred_eq_of_pos w.1, mul_comm])).mp
        (tripotent_decomposition_mul (orthogonal_decomposition_pow (differential_height_coordinate ⟨com_109, w'⟩ i) k.pred) (differential_height_coordinate ⟨com_109, w'⟩ a)))).exists
    exact ⟨k', fun x => p ^ j * C.θ M x i ^ k.pred, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun a =>
      (congrArg _ (funext fun x => (mul_assoc _ _ _).symm)).mp (h a)⟩
  · obtain ⟨T, t, rfl⟩ := (symplectic_comparison_of_auxiliary_bounds D M _ _ _ m h3 b S).2 c
    obtain ⟨f, a, e⟩ : ∃ f ∈ T, f y ≠ 0 := by
      by_contra! z
      exact n ⟨q, z⟩
    obtain ⟨i, P, h, -, rfl⟩ := t a
    obtain ⟨j, h⟩ := (sc (k' * i) _ (mul_comm _ k ▸ orthogonal_decomposition_pow ((w' i _).2 ⟨P, h, fun _ _ => rfl⟩) k)).exists
    exact ⟨_, _, h, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun x z =>
      mul_eq_zero_of_right _ ((congrArg (· ^ k) (z.2 _ a)).trans (zero_pow w.1.ne'))⟩
  · have z := v.ν.pos c.2.1
    obtain ⟨-, l, e⟩ := coordinate_bound_pos_and_attained (C := C) v c.1
    rw [map_div₀, map_pow, div_le_one (pow_pos z κ)]
    exact (a.2.1 y c.1).trans (pow_le_pow_left₀ (coordinate_bound_pos_and_attained v c.1).1.le (e.trans_le ((div_le_one z).1
      ((map_div₀ v.ν _ _).symm.trans_le ((hu _).1 (c.2.2.1 l))))) κ)
  have t := orthogonal_decomposition_of_dvd (differential_height_coordinate w i) h3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero com_109.ne'
  obtain ⟨P, p1, p2⟩ := (w' (k * κ) _).1 ((congrArg (D.OrthogonalTripotentDecomposition M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (tripotent_decomposition_mul ((exists_inverse_matrix v (differential_height_coordinate w) h3).1 a).1 (orthogonal_decomposition_pow t (κ * l))))
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (w' (k * κ) _).1 ((congrArg (D.OrthogonalTripotentDecomposition M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (orthogonal_decomposition_pow t (κ + κ * l)))
  exact ⟨_, P, Q, p1, bracket_quadratic_form_le, (definable_formula_exists_arrays y₀ q).symm.trans_ne (pow_ne_zero _ n), fun y c z => by
    rw [← p2 y c, ← definable_formula_exists_arrays y c]
    simp only [pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ z)]⟩

theorem analytic_polynomial_condition_of_special_linear (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) : analytic_polynomial_condition_129 := fun galois_valuation_estimate cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := WeightedPullbackData D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (sq_le_sum_norm_pow_sq k β (C.θ 3 · i) y) ≤ p ^ a * sum_sq_norm_inner_matrix_mul_vec_eq C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (ordered_family_iso_of_weighted_pullback b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((galois_valuation_estimate D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (sq_le_sum_norm_pow_sq k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact orthogonal_decomposition_of_dvd (s k _ (differential_height_coordinate w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (coordinate_bound_pos_and_attained v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (sum_sq_norm_inner_matrix_mul_vec_eq C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, WeightedPullbackData D D (p ^ j) α → ∀ y ∈ D.X, sum_sq_norm_inner_matrix_mul_vec_eq C v (trdeg_of_independent_coordinate_polynomials α y) ≤ p ^ a * sum_sq_norm_inner_matrix_mul_vec_eq C v y * v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : WeightedPullbackData D D (p ^ j) β := by
      have := weighted_pullback_comp (exists_intertwining_congruence_element (inv_mem g)) b
      rwa [e, ← mul_assoc, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (L.lift_mul_inv_and_inv_mul γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := coordinate_bound_pos_and_attained (C := C) v (x := trdeg_of_independent_coordinate_polynomials α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← weighted_pullback_invariant cn (differential_height_coordinate w i) g b' z, ← e, sq_le_sum_norm_pow_sq, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (automorphy_factor_of_weighted_pullback cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, differential_height_coordinate w, fun α b y z y' z' => ?_⟩
  have mem_subfield_of_algebraic_sequence := u _ (exists_left_inverse_pullback b) (trdeg_of_independent_coordinate_polynomials α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((automorphy_factor_of_weighted_pullback cn b z').2 α⁻¹)
  simp only [inv_mul_of_weighted_pullback b, transform_single_one, analytic_on_complex_ball.P.automorphy_factor_one cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← action_iff_mul_action, inv_mul_of_weighted_pullback b, trace_one_ne_zero_of_finite_extension] at mem_subfield_of_algebraic_sequence
  have n1 := (coordinate_bound_pos_and_attained (C := C) v z).1
  have power_growth_estimate_of_le_pow := (coordinate_bound_pos_and_attained (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left mem_subfield_of_algebraic_sequence (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (sum_sq_norm_inner_matrix_mul_vec_eq C v (trdeg_of_independent_coordinate_polynomials α y') * (v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq C v y))) * c⟩

theorem cartier_of_prime_power_pullback (hp : p.Prime) (h : WeightedPullbackData D D (p ^ j) α) {q} : CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α) := by
  simpa only [Nat.cast_pow, norm_pow, valuation_eq_uniformizer_pow_2 hp, one_pow, inv_one] using cartier_of_period_data (q := q) h
theorem mul_mem_finite_place_sum (hp : p.Prime) {γ δ : matrix_transformation_group D.n} {k : transform_compatible D.n (EventuallyRingHom p)} (h : α ∈ finite_place_sum D j M k) (g : γ ∈ D.norm_kronecker_eq_mul M) (g' : δ ∈ D.norm_kronecker_eq_mul M) :
    inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem δ ∈ finite_place_sum D j M k :=
  ⟨by simpa only [one_mul, mul_one] using weighted_pullback_comp (weighted_pullback_comp (exists_intertwining_congruence_element g) h.1) (exists_intertwining_congruence_element g'), valuation_condition_iff_cartier_1.2 fun q => by
    simpa only [one_mul, mul_one, local_matrix_map_mul] using ((valuation_condition_iff_cartier_1.1 (lift_congruent_one g hp) q).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 h.2 q) (norm_nonneg _) (cartier_operator_of_transform γ)
      ((valuation_condition_iff_cartier_1.1 h.2 q).symm.cartier_of_sub (padic_inv_norm_le_of_dvd q M) (cartier_of_prime_power_pullback hp h.1))).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 (lift_congruent_one g' hp) q) (norm_nonneg _)
        ((cartier_operator_of_transform γ).definable_matrix_mul_eq_one (cartier_of_prime_power_pullback hp h.1)) one_out_action_eq_self⟩

theorem prod_map_permuted_ratio (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (sl : fib_100.SL) (ho : RationalBoxApproximation.analytic_differential_condition_7) : intermediate_field_valuation_condition_22 := by
  rintro D C p _ v j a M κ f u ⟨m, h3, cp⟩ ⟨k, w, hb⟩ F ⟨α, hα⟩
  classical
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := (analytic_polynomial_bound_holds D 1 M m).2 p j u cp
  obtain ⟨f1, f2⟩ := (exists_inverse_matrix v w h3).1 F
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have valuation_eq_uniformizer_pow_2 := fun x q => (coordinate_bound_pos_and_attained (C := C) v (x := x) q).1
  have homogeneous_relation_matrix : ∀ β ∈ finite_place_sum D j M u, ∀ y ∈ D.X, trdeg_of_independent_coordinate_polynomials β y ∈ D.X := fun β b => b.1.2.1.2
  obtain ⟨R, hR⟩ : ∃ R : transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℝ, ∀ β y, R β y = sum_sq_norm_inner_matrix_mul_vec_eq C v (trdeg_of_independent_coordinate_polynomials β y) / (v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) y) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq C v y) :=
    ⟨_, fun _ _ => rfl⟩
  have dp : ∀ β ∈ finite_place_sum D j M u, ∀ y ∈ D.X, 0 < v.ν (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) y) ^ k * sum_sq_norm_inner_matrix_mul_vec_eq C v y := fun β b y q =>
    mul_pos (pow_pos (v.ν.pos (automorphy_factor_of_weighted_pullback cn b.1 q).1) k) (valuation_eq_uniformizer_pow_2 y q)
  have sc : ∀ β ∈ finite_place_sum D j M u, ∃ c : ℂ, ∀ y ∈ D.X, v.ν c * R β y ≤ 1 ∧ 1 ≤ p ^ (a + 1) * (v.ν c * R β y) := fun β b => by
    have o : ∀ y ∈ D.X, ∀ y' ∈ D.X, R β y ≤ p ^ a * R β y' := fun y q y' q' => by
      rw [hR, hR, ← mul_div_assoc, div_le_div_iff₀ (dp β b y q) (dp β b y' q'), mul_assoc ((p : ℝ) ^ a)]
      exact hb β b.1 y q y' q'
    have u := fun y q => le_csSup ⟨_, Set.forall_mem_image.2 fun y q => o y q _ frame_residual⟩ (Set.mem_image_of_mem (R β) (x := y) q)
    obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := exists_mem_Ioc_zpow ((hR β _ ▸ div_pos (valuation_eq_uniformizer_pow_2 _ (homogeneous_relation_matrix β b _ frame_residual)) (dp β b _ frame_residual)).trans_le (u _ frame_residual)) p1
    refine ⟨(p : ℂ) ^ (n + 1), fun y q => ?_⟩
    rw [map_zpow₀, v.hp.2, inv_zpow, inv_mul_le_one₀ (zpow_pos p0 _), mul_left_comm, one_le_inv_mul₀ (zpow_pos p0 _),
      zpow_add_one₀ p0.ne', pow_succ, mul_right_comm]
    exact ⟨(u y q).trans (zpow_add_one₀ p0.ne' n ▸ power_growth_estimate_of_le_pow), mul_le_mul_of_nonneg_right (n1.le.trans (csSup_le
      ⟨_, _, frame_residual, rfl⟩ (Set.forall_mem_image.2 fun y' q' => o y' q' y q))) p0.le⟩
  choose! c hc using sc
  choose! ρ r1 r2 using matrix_submodule_bound_combined
  have s0 : ∀ y ∈ D.X, 0 ≤ hom_100 C v κ f y ∧ hom_100 C v κ f y ≤ 1 := fun y q =>
    ⟨div_nonneg (v.ν.nonneg _) (pow_pos (valuation_eq_uniformizer_pow_2 y q) κ).le, (div_le_one (pow_pos (valuation_eq_uniformizer_pow_2 y q) κ)).2 (f2 y q)⟩
  have s1 : ∀ β ∈ finite_place_sum D j M u, ∀ y ∈ D.X, sq_le_sum_norm_pow_sq (k * κ) (ρ β) f y = sq_le_sum_norm_pow_sq (k * κ) β f y := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    rw [← weighted_pullback_invariant cn f1 g (t2 h).1 q, ← e]
  have s2 : ∀ β ∈ finite_place_sum D j M u, ∀ y ∈ D.X, hom_100 C v κ f (trdeg_of_independent_coordinate_polynomials (ρ β) y) = hom_100 C v κ f (trdeg_of_independent_coordinate_polynomials β y) := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    have z := homogeneous_relation_matrix _ (t2 h) y q
    have n0 := pow_ne_zero (k * κ) (v.ν.pos (complex_matrix_eq_int_cast γ ▸ (automorphy_factor_of_weighted_pullback cn (exists_intertwining_congruence_element g) z).1)).ne'
    rw [congrArg (trdeg_of_independent_coordinate_polynomials · y) e, action_iff_mul_action, matrix_action_eq_arithmetic_action, hom_100, hom_100, f1.2 γ g _ z, show sum_sq_norm_inner_matrix_mul_vec_eq C v (arithmeticAction_1 γ _) = _ * sum_sq_norm_inner_matrix_mul_vec_eq C v _ from
      (iSup_congr fun i => (congrArg v.ν ((w i).2 γ (generated_le_of_subset h3 g) _ z)).trans (map_mul _ _ _)).trans
        (Real.mul_iSup_of_nonneg (v.ν.nonneg _) _).symm, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_div_mul_left _ _ n0]
  have dyadic_quadratic_valuation_bound : ∀ β ∈ T, (fun y => c β ^ κ * sq_le_sum_norm_pow_sq (k * κ) β f y) ∈ intertwining_condition D := fun β b =>
    (intertwining_condition D).smul_mem (((sl D _ (ordered_family_iso_of_weighted_pullback (t2 b).1)).1 M m).choose_spec.2 _ f f1).1 _
  have e : ∀ y ∈ D.X, hom_100 C v (T.card * κ) (fun y => ∏ β ∈ T, c β ^ κ * sq_le_sum_norm_pow_sq (k * κ) β f y) y =
      ∏ β ∈ T, (v.ν (c β) * R β y) ^ κ * hom_100 C v κ f (trdeg_of_independent_coordinate_polynomials β y) := fun y q => by
    rw [hom_100, map_prod, mul_comm T.card, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β b => ?_
    have := (valuation_eq_uniformizer_pow_2 _ (homogeneous_relation_matrix β (t2 b) y q)).ne'
    simp only [hR, sq_le_sum_norm_pow_sq, hom_100, map_mul, map_pow, map_div₀, mul_pow, div_pow, pow_mul]
    field_simp
  have n0 : ∀ β ∈ T, ∀ y ∈ D.X, 0 ≤ v.ν (c β) * R β y := fun β b y q =>
    pos_of_mul_pos_right (one_pos.trans_le (hc β (t2 b) y q).2) (pow_pos p0 _).le |>.le
  have l1 : ∀ y ∈ D.X, ∀ β ∈ T, _ ≤ hom_100 C v κ f (trdeg_of_independent_coordinate_polynomials β y) := fun y q β b => (e y q).trans_le (by
    have u := fun β b => mul_le_of_le_one_left (s0 _ (homogeneous_relation_matrix β (t2 b) y q)).1 (pow_le_one₀ (n := κ) (n0 β b y q) (hc β (t2 b) y q).1)
    have u0 := fun β b => mul_nonneg (pow_nonneg (n0 β b y q) κ) (s0 _ (homogeneous_relation_matrix β (t2 b) y q)).1
    rw [← Finset.mul_prod_erase T _ b]
    exact (mul_le_of_le_one_right (u0 β b) (Finset.prod_le_one₀ (fun β b => u0 β (Finset.mem_of_mem_erase b)) fun β b =>
      (u β (Finset.mem_of_mem_erase b)).trans (s0 _ (homogeneous_relation_matrix β (t2 (Finset.mem_of_mem_erase b)) y q)).2)).trans (u β b))
  have ne : T.Nonempty := ⟨_, (r1 α hα).1⟩
  refine ⟨T.card, fun y => ∏ β ∈ T, c β ^ κ * sq_le_sum_norm_pow_sq (k * κ) β f y, ne.card_pos, t1, (exists_inverse_matrix v w h3).2 ⟨⟨(congrArg (· ∈ intertwining_condition D)
    (Finset.prod_fn T _)).mp ((intertwining_condition D).prod_mem dyadic_quadratic_valuation_bound), fun γ g y q => ?_⟩, fun y q => (div_le_one (pow_pos (valuation_eq_uniformizer_pow_2 y q) _)).1 ((l1 y q _ ne.choose_spec).trans
      (s0 _ (homogeneous_relation_matrix _ (t2 ne.choose_spec) y q)).2)⟩, fun y q => ⟨fun β b => ⟨s2 β b y q ▸ l1 y q _ (r1 β b).1, fun n o => ?_⟩, ?_⟩⟩
  · have h : ∀ β ∈ T, β * inv_height_bound_iff_mul_mem γ ∈ finite_place_sum D j M u := fun β b => by
      simpa only [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from L.matrix_lift_one, one_mul] using mul_mem_finite_place_sum v.hp.1 (t2 b) (one_mem _) g
    have i : Set.InjOn (fun β => ρ (β * inv_height_bound_iff_mul_mem γ)) T := fun β b β' b' z => by
      obtain ⟨-, δ, c, e⟩ := r1 _ (h β b)
      obtain ⟨-, δ', c', e'⟩ := r1 _ (h β' b')
      refine (r2 β (t2 b) β ⟨b, 1, one_mem _, by rw [show inv_height_bound_iff_mul_mem 1 = 1 from L.matrix_lift_one, one_mul]⟩).trans (r2 β (t2 b) β'
        ⟨b', δ * δ'⁻¹, mul_mem c (inv_mem c'), (IsUnit.of_mul_eq_one (M := transform_compatible D.n ℚ) _ (L.lift_mul_inv_and_inv_mul γ).1).mul_right_cancel ?_⟩).symm
      refine e.trans (Eq.symm ((mul_assoc _ _ _).trans ((congrArg _ e').trans ?_)))
      rw [← mul_assoc, ← matrix_cast_mul_1, inv_mul_cancel_right]
      exact congrArg _ z.symm
    simp only [← matrix_action_eq_arithmetic_action, weighted_transform_composition cn (exists_intertwining_congruence_element g) q, Finset.prod_mul_distrib, Finset.prod_const, complex_matrix_eq_int_cast]
    rw [Finset.prod_nbij (f := fun β => sq_le_sum_norm_pow_sq (k * κ) (β * inv_height_bound_iff_mul_mem γ) f y) (g := fun β => sq_le_sum_norm_pow_sq (k * κ) β f y) _ (fun β b => (r1 _ (h β b)).1) i (Finset.surjOn_of_injOn_of_card_le _ (fun β b => (r1 _ (h β b)).1) i le_rfl)
      fun β b => (s1 _ (h β b) y q).symm]
    ring
  · have matrix_reduction_of_auxiliary_bounds := fun f h => ((ho D).2.1 f h).1 y q
    have c1 : ContinuousWithinAt (fun x => c (ρ β) ^ κ / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x ^ (k * κ) *
        ∏ β ∈ T.erase (ρ β), c β ^ κ * sq_le_sum_norm_pow_sq (k * κ) β f x) D.X y := (continuousWithinAt_const.div
      ((matrix_reduction_of_auxiliary_bounds _ ((ho D).1 _)).pow _) (pow_ne_zero _ (automorphy_factor_of_weighted_pullback cn b.1 q).1)).mul (tendsto_finsetProd _ fun β b =>
        matrix_reduction_of_auxiliary_bounds _ (dyadic_quadratic_valuation_bound β (Finset.mem_of_mem_erase b)).1)
    have c2 := (o.comp_tendsto (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt (x := y)).tendsto_nhdsWithin
      (homogeneous_relation_matrix β b))).trans ((((LinearMap.toContinuousLinearMap (exists_positive_trace_ratio β).mulVecLin).isBigO_sub _ y).congr_left
        fun x => mulVec_sub (exists_positive_trace_ratio β) x y).norm_norm.pow n)
    refine ((c1.tendsto.isBigO_one ℝ).mul c2).congr' (eventually_nhdsWithin_of_forall fun x z => ?_)
      (.of_forall fun x => one_mul _)
    simp only [← Finset.mul_prod_erase T _ (r1 β b).1, s1 β b x z]
    rw [sq_le_sum_norm_pow_sq, mul_right_comm, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  obtain ⟨β, b, h⟩ := T.exists_min_image (fun β => hom_100 C v κ f (trdeg_of_independent_coordinate_polynomials β y)) ne
  refine ⟨β, t2 b, ?_⟩
  rw [e y q, pow_mul _ _ T.card, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => (s0 _ (homogeneous_relation_matrix β (t2 b) y q)).1) fun β' b' => (h β' b').trans ?_
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (s0 _ (homogeneous_relation_matrix β' (t2 b') y q)).1 (one_le_pow₀ (hc β' (t2 b') y q).2)

end finite_scale_index.PadicLieComparison.Q
