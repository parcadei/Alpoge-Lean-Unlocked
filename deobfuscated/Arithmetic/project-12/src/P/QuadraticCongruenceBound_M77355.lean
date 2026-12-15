import P.PrimeSpecializationOfUniformizer_M84647

noncomputable section
namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

theorem quadratic_congruence_bound {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (h_loc_9582 : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have has_deriv_at_linear_mul_difference : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by c2 two, (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  c2 two, f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * has_deriv_at_linear_mul_difference + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * h_loc_9582
theorem eq_of_cubic_comparison {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (pair_eq_code_of_equality : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t
theorem FilteredRationalSection.fin {C : BlockMatrixModel K t} {μ π a δ s w b c r n Q : complex_function_subalgebra K t} (N : FilteredRationalSection C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, PeriodGrowthBounds k → PeriodGrowthBounds k' → PeriodGrowthBounds m → m ≠ 0 → o153732 (T * C.x' - C.x * C.t' - k * C.x * T) ≤ o153732 (μ * m) →
      o153732 (C.z' - k' * C.z) ≤ o153732 (μ * m) → ∃ j, PeriodGrowthBounds j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 m) :
    o153732 ((π ^ 2) ^ 16) = 1 / 2 ∧ o153732 (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', PeriodGrowthBounds k ∧ PeriodGrowthBounds k' ∧ o153732 (C.z ^ 8 - k * T ^ 8 - k') ≤ o153732 ((π ^ 2) ^ 28)) ∧
    (∃ j, PeriodGrowthBounds j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 ((π ^ 2) ^ 24)) ∧ ∃ k k', PeriodGrowthBounds k ∧ PeriodGrowthBounds k' ∧ o153732 (k - 1) < 1 ∧
      o153732 (k' ^ 4 - 2) < 1 / 2 ∧ o153732 (C.x ^ 2 + k * T ^ 2 - k' * C.z) ≤ o153732 ((π ^ 2) ^ 8) := by
  have := N.period_growth_1; have := N.bounded_weighted_family_estimate; have := N.cc; have := N.valuation_det_le_of_span
  have period_growth := N.period_growth
  have period_growth_bounds := N.period_growth_bounds
  have mu_ne_zero := N.toNormalizedWeightCoordinates.mu_ne_zero
  have base_change_morphism := N.toNormalizedWeightCoordinates.base_change_morphism
  have hφ : o153732 (π ^ 2) < 1 := (congrArg o153732 (pow_two π)).trans_lt ((mul_le_left_1 _ _).trans_lt N.hπ)
  obtain ⟨tendsto_inv_pow_at_top_zero, h0⟩ := eighth_power_expansion μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, exists_alg_equiv_of_fixed_values, hj⟩ : ∃ j, PeriodGrowthBounds j ∧ o153732 (C.p - j * C.x * C.z) ≤ o153732 (μ ^ 7) := by
    obtain ⟨evr_100, blm_100⟩ := N.both (m := μ * μ ^ 7) PeriodGrowthBounds.exists_bounded_local_ideal_expansion PeriodGrowthBounds.exists_bounded_local_ideal_expansion PeriodGrowthBounds.exists_bounded_local_ideal_expansion (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact mul_le_left_1 _ _)
    exact sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 7 mu_ne_zero) evr_100 blm_100
  obtain ⟨e, k, l, g, L, ce, arithmetic_analytic_parametrization_base_change, cl, hg, hL, evr_100, blm_100, def_100⟩ :=
    N.prime_specialization_of_uniformizer exists_alg_equiv_of_fixed_values (hj.trans ((congrArg o153732 (by ring)).trans_le (mul_le_left_1 (μ ^ 2) (μ ^ 5))))
  have ne : o153732 e ^ 2 = o153732 μ := by
    rw [← sum_compl_coordinates_pow_nonneg_1, ← operator_neg μ]
    refine value_eq_of_sub_lt ?_
    rw [sub_neg_eq_add, operator_neg]
    refine (blm_100.trans hL).trans_lt (max_lt ((congrArg o153732 (pow_two μ)).trans_lt (period_growth.weight_lt_of_boundary_bound mu_ne_zero N.hμ)) ?_)
    exact (congrArg o153732 (by ring)).trans_lt (period_growth.weight_lt_of_boundary_bound mu_ne_zero ((mul_le_left_1 _ (π ^ 2)).trans_lt hφ))
  have lie_generators_eq_smul : o153732 e = o153732 (π ^ 2) := by
    have a1 : o153732 (μ * π ^ 2) = o153732 e ^ 2 * o153732 (π ^ 2) := by rw [period_growth.sum_compl_coordinates_mul_nonneg_1, ne]
    refine eq_of_cubic_comparison (x := o153732 (μ * π ^ 2 + e ^ 3)) (norm_pos_of_ne_zero_1 fun z => (norm_pos_of_ne_zero_1 mu_ne_zero).ne' (by rw [← ne, z, eval_det_eq_zero_of_rank_le]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (norm_pos_of_ne_zero_1 base_change_morphism) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← sum_compl_coordinates_pow_nonneg_1, ← sum_compl_coordinates_pow_nonneg_1, ← (period_growth_bounds.pow 2).sum_compl_coordinates_mul_nonneg_1]; exact def_100.trans hL
    · rw [← a1] at z ⊢
      exact value_eq_of_sub_lt (by rwa [add_sub_cancel_left, sum_compl_coordinates_pow_nonneg_1])
    · rw [← a1, ← sum_compl_coordinates_pow_nonneg_1] at z
      rw [← sum_compl_coordinates_pow_nonneg_1]; exact value_eq_of_sub_lt (by rwa [add_sub_cancel_right])
  have nm : o153732 μ = o153732 ((π ^ 2) ^ 2) := by rw [← ne, lie_generators_eq_smul, sum_compl_coordinates_pow_nonneg_1 (π ^ 2)]
  have homogeneous_relation_matrix : max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ)) ≤ o153732 (((π ^ 2) ^ 2) ^ 2) := by
    rw [(period_growth_bounds.pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1 μ, sum_compl_coordinates_pow_nonneg_1 ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans homogeneous_relation_matrix
  obtain ⟨η, rfl, commute_of_commute_minpoly, -⟩ := period_growth_bounds.galois_prime_set_estimate lie_generators_eq_smul.le
  replace commute_of_commute_minpoly := commute_of_commute_minpoly ce
  have h_loc_24927 : o153732 η = 1 := by
    rw [period_growth_bounds.sum_compl_coordinates_mul_nonneg_1] at lie_generators_eq_smul; exact mul_left_cancel₀ (norm_pos_of_ne_zero_1 base_change_morphism).ne' (lie_generators_eq_smul.trans (mul_one _).symm)
  obtain ⟨u, rfl, eventually_one_le_weighted_norm_sq, -⟩ := (period_growth_bounds.pow 2).galois_prime_set_estimate nm.le
  replace eventually_one_le_weighted_norm_sq := eventually_one_le_weighted_norm_sq period_growth
  obtain ⟨G, rfl, -⟩ := (period_growth_bounds.pow 2).galois_prime_set_estimate (le_of_pow_le_pow two_ne_zero (evr_100.trans hL))
  obtain ⟨m, rfl, -⟩ := (period_growth_bounds.pow 2).galois_prime_set_estimate (le_of_pow_le_pow two_ne_zero (N.hn.trans homogeneous_relation_matrix))
  obtain ⟨i, h4, -⟩ := ((period_growth_bounds.pow 2).pow 2).galois_prime_set_estimate (blm_100.trans hL)
  obtain ⟨x, hx, -⟩ := ((period_growth_bounds.pow 2).pow 2).galois_prime_set_estimate (def_100.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 base_change_morphism) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 base_change_morphism) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := period_growth_bounds.galois_prime_set_estimate (g := η - 1) (by
    have := mul_le_left_1 (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (commute_of_commute_minpoly.pow 2).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1 η, h_loc_24927,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have exists_uniform_power_eq : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z N.hπ] at this
    c2 (R.G v).two, this
  have mat_110 : ∀ {y z : complex_function_subalgebra K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → o153732 y < 1 / 2 := fun a1 a2 =>
    ((congrArg o153732 a1).trans_lt ((PeriodGrowthBounds.linear_differential_operator_identity 2).weight_lt_of_boundary_bound C.double_imaginary_cube_add_ne_zero ((R.ker _).2 a2))).trans_eq C.power_growth_estimate_of_le_pow
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, c1, h_loc_22604, hβ⟩ : ∃ shifted_commutator_sandwich_eq_zero mul_106, PeriodGrowthBounds shifted_commutator_sandwich_eq_zero ∧ PeriodGrowthBounds mul_106 ∧ o153732 (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * shifted_commutator_sandwich_eq_zero * T ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * mul_106)) ≤ o153732 ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by cn, by cn, ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := exists_maximal_kernel_element ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (period_growth_bounds.pow 12).galois_prime_set_estimate (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * T ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + T + π ^ 2 * s =
          k * T ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        c2 two, ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg o153732 (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (mul_le_left_1 _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * tendsto_inv_pow_at_top_zero)))
  have val_173 : o153732 u = 1 := le_antisymm (exists_compatible_coordinate_lift _) (le_of_not_gt fun z => one_ne_zero ((exists_uniform_power_eq R.root).symm.trans (R.z z _)))
  refine ⟨?_, mat_110 (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (period_growth.pow 8).mul c1, PeriodGrowthBounds.tendsto_of_flat_valuation_transfer.add ((period_growth.pow 8).mul h_loc_22604), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by cn, by cn, ?_, ?_, ?_⟩
  · rw [← C.power_growth_estimate_of_le_pow, show (2 : complex_function_subalgebra K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (eventually_one_le_weighted_norm_sq.pow 4).sum_compl_coordinates_mul_nonneg_1, sum_compl_coordinates_pow_nonneg_1 u, val_173,
      one_pow, one_mul]
  · rw [map_sub, map_pow, exists_uniform_power_eq, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (period_growth_bounds.pow 28).galois_prime_set_estimate hβ
    obtain ⟨V, hV, -⟩ := (period_growth.pow 7).galois_prime_set_estimate hj
    obtain ⟨evr_100, blm_100⟩ := N.both (m := (π ^ 2) ^ 28) ((period_growth.pow 8).mul c1) ((period_growth.pow 8).mul h_loc_22604) exists_alg_equiv_of_fixed_values
      ((congrArg o153732 (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (shifted_commutator_sandwich_eq_zero * T ^ 8 + mul_106) * hV)).trans_le
        (mul_le_left_1 _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (shifted_commutator_sandwich_eq_zero * T ^ 8 + mul_106) * V)))
    have e : o153732 ((π ^ 2) ^ 28) = o153732 ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, eventually_one_le_weighted_norm_sq.sum_compl_coordinates_mul_nonneg_1, val_173, one_mul]
    obtain ⟨j', symplectic_congruences, hj'⟩ := sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 26 base_change_morphism) (evr_100.trans e.le) (blm_100.trans e.le)
    exact ⟨j', symplectic_congruences, hj'.trans ((congrArg o153732 (by ring)).trans_le (mul_le_left_1 ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (mul_le_left_1 _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact mat_110 (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, exists_uniform_power_eq, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := exists_maximal_kernel_element ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have le_one_sub_inv_mul := congrArg ψ N.ha
    have iterate_two_pow_le_ack := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack ⊢
    exact quadratic_congruence_bound (by rw [a0, g1, mul_zero]) a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack g1

end w_arith.ValueGroupArithmetic
