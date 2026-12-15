import P.DifferentialHeightData_M94968
import P.FgAdjoinAndIsTranscendenceBasis_M03977

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace differential_independence_3

theorem analytic_order_conjugate {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : analytic_order_condition n T) (a : U * U' = 1) (b : U' * U = 1) :
    analytic_order_condition n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold analytic_order_condition at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem exists_frame_conjugation (L : height_data_analytic_differential_condition) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : analytic_order_condition n T) (w : DifferentialHeightData T X (-2)) (k : ℕ) :
    (1 - adjoint_sub_eq_smul_imaginary_unit n (k + 1) T) * X * adjoint_sub_eq_smul_imaginary_unit n (k + 1) T = X * thi_100 n k T ∧ thi_100 n k T * X * adjoint_sub_eq_smul_imaginary_unit n k T = thi_100 n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (thi_100 n k T) (adjoint_sub_eq_smul_imaginary_unit n k T) := ske_100 o k
  have e : adjoint_sub_eq_smul_imaginary_unit n (k + 1) T = adjoint_sub_eq_smul_imaginary_unit n k T + thi_100 n k T := sum_range_succ _ _
  have a : adjoint_sub_eq_smul_imaginary_unit n (k + 1) T * X = X * adjoint_sub_eq_smul_imaginary_unit n k T := by
    rw [adjoint_sub_eq_smul_imaginary_unit, adjoint_sub_eq_smul_imaginary_unit, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (adjoint_sub_eq_smul_imaginary_unit n k T + thi_100 n k T) - X * r.assemble_coefficient_data - X * r.twisted_mul_iterate
  · linear_combination (norm := noncomm_ring) -thi_100 n k T * a + r.graded_generator_bound * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem differential_height_star {T X : A} (h : star T = T) (w : DifferentialHeightData T X (-2)) : DifferentialHeightData T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold DifferentialHeightData
  rw [← neg_inj, ← this, neg_sub]

theorem theta_data_self_adjoint (L : height_data_analytic_differential_condition) {T : A} (h : star T = T) : (∀ k, star (thi_100 n k T) = thi_100 n k T) ∧ star (exists_combined_theta_data n T) = exists_combined_theta_data n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem prime_condition_change_point (h : FlatGradedFrame norm_condition_at n O N θ U U') (hs : s ∈ O) :
    FlatGradedFrame norm_condition_at n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.transfer_invariant_valuation_predicate, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem mat_109 (h : FlatGradedFrame norm_condition_at n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      TranslatedFrame n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have exists_alg_equiv_of_fixed_values : ∀ t ∈ O, ∀ (X : A) (c : ℂ), DifferentialHeightData (N t) X c → DifferentialHeightData (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold DifferentialHeightData at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => analytic_order_conjugate (h.transfer_invariant_valuation_predicate t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨exists_alg_equiv_of_fixed_values t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := exists_alg_equiv_of_fixed_values t ht _ _ (differential_height_star (h.transfer_invariant_valuation_predicate t ht).2 (h.wt t ht v))
    change DifferentialHeightData _ (-(U t * star (θ t v) * U' t)) 2
    unfold DifferentialHeightData at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem exists_quartic_duplication_matrix [FiniteDimensional ℂ B] (mem_of_compatible_ring_lift : cont_diff_on_of_complex_differentiable_on) (L : height_data_analytic_differential_condition) (fd : analytic_differential_condition_65) (weierstrass_polynomial : analytic_differential_condition_8)
    (h : FlatGradedFrame norm_condition_at n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (mem_subfield_of_algebraic_sequence : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, analytic_at_point (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * thi_100 n 0 (N t) = thi_100 n 0 (N s) * U t * thi_100 n 0 (N t)) ∧
    compatible_derivation s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := mat_109 h
  have exists_uniform_length_of_degree_growth := fun t ht => (L A n _).2.2.1 (mv.transfer_invariant_valuation_predicate t ht)
  have height_one_prime_weight := fun t ht => (L A n _).2.2.1 (h.transfer_invariant_valuation_predicate t ht).1
  have h_loc_8453 := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G period_function_space extend_with_witnesses G2 using fun k => weierstrass_polynomial B A O (fun t => adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (ske_100 (exists_uniform_length_of_degree_growth t ht).1 k).assemble_coefficient_data) (h_loc_8453 k) s hs
  have h_loc_18393 := compatible_derivation_linear_shift (s := s) (θ s)
  have h_loc_7324 : ∀ k, compatible_derivation s 1 fun t => adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t) - adjoint_sub_eq_smul_imaginary_unit n k (N s) := fun k => by
    have := order_one_of_is_big_o (h_loc_8453 k s hs).isBigO
    simp only [e1, e2, u1, mem_subfield_of_algebraic_sequence, one_mul, mul_one] at this
    exact (this.add (((h_loc_18393.is_algebraic_of_mem_adjoin_1 _).siegel_lattice_integrality _).add ((h_loc_18393.star.exi_106.is_algebraic_of_mem_adjoin_1 _).siegel_lattice_integrality _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, mem_subfield_of_algebraic_sequence, one_mul, mul_one] at period_function_space extend_with_witnesses G2
  have bounded_relation_complexity_comp : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := mem_of_compatible_ring_lift B A (G k) W twm_100 fun t ht => (tez_100 t ht).1.differentiableWithinAt
    exact mem_of_superset (twm_100.mem_nhds analytic_tensor_entry) fun t ht => ⟨(tez_100 t ht).1,
      ((c.contDiffAt (twm_100.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have h_mem_741 : ∀ k, compatible_derivation s 2 fun t => G k t - adjoint_sub_eq_smul_imaginary_unit n k (N s) - (1 - adjoint_sub_eq_smul_imaginary_unit n k (N s)) * θ s (t - s) * adjoint_sub_eq_smul_imaginary_unit n k (N s) := fun k =>
    (second_order_taylor_remainder ((bounded_relation_complexity_comp k).mono fun _ a => a.1) (bounded_relation_complexity_comp k).self_of_nhds.2).eq fun t => by rw [period_function_space, extend_with_witnesses]
  have sc : ∀ k (T : A), adjoint_sub_eq_smul_imaginary_unit n (k + 1) T = adjoint_sub_eq_smul_imaginary_unit n k T + thi_100 n k T := fun k T => sum_range_succ _ _
  have log_growth_bound_2 : ∀ k, Or (thi_100 n k (N s)) (adjoint_sub_eq_smul_imaginary_unit n k (N s)) := ske_100 (height_one_prime_weight s hs).1
  have hat : ∀ t ∈ O, ∀ k, thi_100 n k (U t * N t * U' t) = U t * thi_100 n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have h_loc_14723 : ∀ t ∈ O, ∀ k, Or (thi_100 n k (U t * N t * U' t)) (adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t)) := fun t ht => ske_100 (exists_uniform_length_of_degree_growth t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, BoundedCentralizerWitness (G k t) (adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t)) (adjoint_sub_eq_smul_imaginary_unit n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have block_diagonal_adjoint := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    eval_sum_elim_eq_algebra_map_mul (G₁ := G (k + 1) t) (log_growth_bound_2 k) (h_loc_14723 t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => block_diagonal_adjoint k
  obtain ⟨sp, sσ⟩ := theta_data_self_adjoint (n := n) L (h.transfer_invariant_valuation_predicate s hs).2
  have fl : ∀ t ∈ O, ∀ k, exists_combined_theta_data n (N s) * thi_100 n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * thi_100 n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [mem_subfield_of_algebraic_sequence, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (height_one_prime_weight t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * exists_combined_theta_data n (N t) * (h.inv t ht).2 * thi_100 n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, exists_combined_theta_data n (N s) * thi_100 n k (N s) = thi_100 n k (N s) * exists_combined_theta_data n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), thi_100 n k (N t) * (U' t * G (k + 1) t) * thi_100 n k (N s),
    fun t => ∑ k ∈ range (n + 1), thi_100 n k (N s) * ((1 - G k t) * U t) * thi_100 n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (height_one_prime_weight s hs).2.2.1
    rw [mem_subfield_of_algebraic_sequence, one_mul, period_function_space, sc, mul_add, (log_growth_bound_2 k).graded_generator_bound, zero_add, (log_growth_bound_2 k).pp, (log_growth_bound_2 k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (height_one_prime_weight s hs).2.2.1
    rw [u1, mul_one, period_function_space, mul_sub, (log_growth_bound_2 k).graded_generator_bound, sub_zero, mul_one, (log_growth_bound_2 k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), thi_100 n k (N s) * ((1 - G k t) * U t) * thi_100 n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), thi_100 n k (N t) * (U' t * G (k + 1) t) * thi_100 n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          thi_100 n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * thi_100 n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, iterate_two_pow_le_ack⟩ := a k hk
      have w := ((height_one_prime_weight t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := sum_mul_orthogonal_idempotent (height_one_prime_weight t ht).1 (height_one_prime_weight t ht).2.1 (fun k => thi_100 n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (exists_frame_conjugation L (mv.transfer_invariant_valuation_predicate t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := iterate_two_pow_le_ack v
      have i := (h.inv t ht).2
      generalize adjoint_sub_eq_smul_imaginary_unit n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), thi_100 n k (N s) * ((1 - G k t) * U t) * thi_100 n k (N t)) = Z at *
      have x1 : U t * θ t v * thi_100 n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * thi_100 n k (N t) * U' t * G (k + 1) t
      have deformed_anticommutator : Z * θ t v * thi_100 n k (N t) = thi_100 n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * thi_100 n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) deformed_anticommutator * (U' t * G (k + 1) t) * thi_100 n k (N s) +
        thi_100 n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * thi_100 n k (N s) +
        thi_100 n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * thi_100 n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => bounded_relation_complexity_comp (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (mul_sum_orthogonal_idempotents (height_one_prime_weight t ht).1 (height_one_prime_weight t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (height_one_prime_weight s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (mul_sum_orthogonal_idempotents (height_one_prime_weight s hs).1 (height_one_prime_weight s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (height_one_prime_weight t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.root_coordinate_subspace, adjoint_sub_eq_smul_imaginary_unit, sum_range_zero, mul_zero]
      rw [sum_mul_orthogonal_idempotent (height_one_prime_weight t ht).1 (height_one_prime_weight t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => differential_height_star (h.transfer_invariant_valuation_predicate s hs).2 (w t)
    have sF : ∀ k, star (adjoint_sub_eq_smul_imaginary_unit n k (N s)) = adjoint_sub_eq_smul_imaginary_unit n k (N s) := fun k => by simp only [adjoint_sub_eq_smul_imaginary_unit, star_sum, sp]
    have integer_matrix_certificate_spec := fun k => term (s := s) (g := fun t => G (k + 1) t * thi_100 n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t)) (log_growth_bound_2 k) (sp k) (sF k) (height_one_prime_weight s hs).2.2.2.2.1 (cp k)
      (by simp only [adjoint_sub_eq_smul_imaginary_unit, mul_sum, sum_mul, cp])
      (fun t => ((height_one_prime_weight s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((height_one_prime_weight s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (exists_frame_conjugation L (h.transfer_invariant_valuation_predicate s hs).1 (w t) k).2) (by
        filter_upwards [block_diagonal_adjoint k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (log_growth_bound_2 k).pp], by rw [← mul_assoc, a.2.1, (log_growth_bound_2 k).twisted_mul_iterate], b.GP, b.SignedConeAction, (h_loc_14723 t ht k).assemble_coefficient_data, ?_⟩
        have : star (exists_combined_theta_data n (N s) * adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t)) = exists_combined_theta_data n (N s) * adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t) := by
          rw [adjoint_sub_eq_smul_imaginary_unit, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (theta_data_self_adjoint (n := n) L (h.transfer_invariant_valuation_predicate t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) h_loc_18393
      (((h_mem_741 (k + 1)).siegel_lattice_integrality (thi_100 n k (N s))).eq fun t => by
        rw [(exists_frame_conjugation L (h.transfer_invariant_valuation_predicate s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (log_growth_bound_2 k).twisted_mul_iterate + (log_growth_bound_2 k).pp + θ s (t - s) * (log_growth_bound_2 k).pp) (h_mem_741 k) (h_loc_7324 k)
    refine (compatible_derivation.pol_100 (S := range (n + 1)) fun k _ => integer_matrix_certificate_spec k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, thi_100 n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold DifferentialHeightData at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), thi_100 n k (N t) * (U' t * G (k + 1) t) * thi_100 n k (N s)) =
            ∑ k ∈ range (n + 1), thi_100 n k (N s) * (star (G (k + 1) t) * star (U' t)) * thi_100 n k (N t) := by
          simp only [star_sum, star_mul, sp, (theta_data_self_adjoint (n := n) L (h.transfer_invariant_valuation_predicate t ht).2).1, mul_assoc]
        rw [this, mul_sum_orthogonal_idempotents (height_one_prime_weight t ht).1 (height_one_prime_weight t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : exists_combined_theta_data n (N s) * star (G (k + 1) t * thi_100 n k (N s)) * exists_combined_theta_data n (N s) * (1 - adjoint_sub_eq_smul_imaginary_unit n k (U t * N t * U' t)) *
            (G (k + 1) t * thi_100 n k (N s)) = exists_combined_theta_data n (N s) * thi_100 n k (N s) * star (G (k + 1) t) *
              (exists_combined_theta_data n (N s) * thi_100 n k (U t * N t * U' t)) * G (k + 1) t * thi_100 n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(exists_combined_theta_data n (N s) * thi_100 n k (N s) * star (G (k + 1) t) * exists_combined_theta_data n (N s)) * (a k hk).2.2.1 * thi_100 n k (N s)
        rw [x, fl t ht, (height_one_prime_weight s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * thi_100 n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), thi_100 n k (N s) = 1 from (height_one_prime_weight s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * thi_100 n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (log_growth_bound_2 k).pp

end differential_independence_3

theorem algebraic_of_analytic_differential : cont_diff_on_of_complex_differentiable_on → height_data_analytic_differential_condition → analytic_differential_condition_65 → analytic_differential_condition_8 → flat_graded_frame_cubic_remainder_bounds := by
  intro mem_of_compatible_ring_lift L fd weierstrass_polynomial B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, map_zeta_ratio_inv_action, integral_of_derivation_valuation_bounds, e, o⟩ := differential_independence_3.exists_quartic_duplication_matrix mem_of_compatible_ring_lift L fd weierstrass_polynomial (differential_independence_3.prime_condition_change_point h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have h_loc_18393 := differential_independence_3.compatible_derivation_linear_shift (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (differential_independence_3.exi_104 (K := fun t => Z t * star (Z t)) ((h_loc_18393.mul h_loc_18393.star).fg_adjoin_and_is_transcendence_basis (h_loc_18393.star.mul h_loc_18393)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star map_zeta_ratio_inv_action).trans (star_one _), by simpa only [star_star] using integral_of_derivation_valuation_bounds, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (thi_100 n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end ProjectiveVarieties_1.centralizes_rational_vector
