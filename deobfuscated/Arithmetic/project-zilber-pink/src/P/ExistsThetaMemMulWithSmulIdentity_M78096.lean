import P.WeightPairingOfTwistedConjugacy_M52665
import P.MapPowAndAevalOfMapMulRight_M29272
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.Z.Moc_103
open Matrix Complex Filter Topology Metric
open finite_scale_index.analytic_on_complex_ball (finite_family_type smooth_continuity_condition_2 sum_100)
open SiegelGeometry (ex)
variable {D : IsHypersurfacePresentation}

theorem scale_upper_bound {K B A t y l n : ℝ} (K0 : 0 ≤ K) (constantZero_1 : 0 ≤ B) (exists_preimage_of_mem_degree_zero : 0 ≤ A) (t0 : 0 ≤ t) (frame_residual : 0 ≤ y) (h : n ≤ B)
    (h1 : t ≤ K * l) (h2 : l ≤ A * t) (h4 : 2⁻¹ * l ≤ n + y) (h5 : y ≤ n + 2⁻¹ * l) :
    t ≤ (2 * K * (1 + B) + (B + A)) * (1 + y) ∧ y ≤ (2 * K * (1 + B) + (B + A)) * (1 + t) := by
  have abv_100 : l ≤ 2 * ((1 + B) * (1 + y)) := by linarith [mul_nonneg constantZero_1 frame_residual]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left abv_100 K0, (by positivity : 0 ≤ (B + A) * (1 + y))],
    by linarith [(by positivity : 0 ≤ 2 * K * (1 + B) * (1 + t)), mul_nonneg constantZero_1 t0, mul_nonneg exists_preimage_of_mem_degree_zero t0]⟩
theorem exists_norm_bounds_of_linear_independent {m n : ℕ} {v : Fin m → Fin n → ℝ} (h : LinearIndependent ℝ v) : ∃ K A : ℝ, 0 ≤ K ∧ 0 < A ∧
    ∀ t : Fin m → ℝ, ‖t‖ ≤ K * ‖∑ j, t j • v j‖ ∧ ‖∑ j, t j • v j‖ ≤ A * ‖t‖ := by
  obtain ⟨L, e⟩ : ∃ L : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ, ∀ t, L t = ∑ j, t j • v j :=
    ⟨Fintype.linearCombination ℝ v, Fintype.linearCombination_apply ℝ v⟩
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun g z => funext
    (Fintype.linearIndependent_iff.1 h g ((e g).symm.trans z)))
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := (LinearMap.toContinuousLinearMap L).bound
  refine ⟨K, A, K.2, exists_preimage_of_mem_degree_zero, fun t => ?_⟩
  rw [← e]
  exact ⟨hK.le_mul_norm (map_zero L) t, hA t⟩
theorem half_shift_triangle_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (y l : E) :
    2⁻¹ * ‖l‖ ≤ ‖y + (2⁻¹ : ℝ) • l‖ + ‖y‖ ∧ ‖y‖ ≤ ‖y + (2⁻¹ : ℝ) • l‖ + 2⁻¹ * ‖l‖ := by
  rw [show 2⁻¹ * ‖l‖ = ‖(2⁻¹ : ℝ) • l‖ by rw [norm_smul]; simp]
  exact ⟨(congrArg norm (add_sub_cancel_left _ _)).symm.trans_le (norm_sub_le _ _),
    (congrArg norm (add_sub_cancel_right _ _)).symm.trans_le (norm_sub_le _ _)⟩
theorem transcendence_under_algebraic_extension (a : D.CompactDomainData) : ∃ C : ℝ, 0 < C ∧ ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ a.K, ∀ y,
    D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y → ‖t‖ ≤ C * (1 + ‖y‖) ∧ ‖y‖ ≤ C * (1 + ‖t‖) := by
  obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨K, A, K0, exists_preimage_of_mem_degree_zero, hK⟩ := exists_norm_bounds_of_linear_independent (v := fun j i => (a.N j i : ℝ))
    (by
      have : LinearIndependent ℝ fun j => algebraMap ℤ ℝ ∘ a.N j := linearIndependent_algebraMap_comp_iff.2
        (Fintype.linearIndependent_iff.2 fun g h => Fintype.linearIndependent_iff.1 a.ind g
          (funext fun i => by simpa using congrFun h i))
      simpa only [Function.comp_def, eq_intCast] using this)
  refine ⟨2 * K * (1 + |B|) + (|B| + A), by positivity, fun t t0 x hx y tr => ?_⟩
  refine scale_upper_bound K0 (abs_nonneg B) exists_preimage_of_mem_degree_zero.le (norm_nonneg _) (norm_nonneg _) ?_ (hK t).1 (hK t).2 (half_shift_triangle_bounds y _).1 (half_shift_triangle_bounds y _).2
  simp only [Finset.smul_sum, smul_smul, inv_mul_eq_div]
  rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1] at tr
  exact (hB t t0 x hx y tr).trans (le_abs_self B)
theorem norm_ex_imaginary (M : ℕ) (t : ℝ) : ‖ex (I * t / (2 * M))‖ = Real.exp (-(Real.pi * t / M)) := by
  rw [ex, show 2 * Real.pi * I * (I * t / (2 * M)) = ((-(Real.pi * t / M) : ℝ) : ℂ) by
    push_cast; linear_combination (Real.pi * t / M : ℂ) * I_mul_I, norm_exp, ofReal_re]
theorem exists_theta_mem_mul_with_smul_identity {M : ℕ} (M0 : 0 < M) {η : ℝ} {q : ℂ} (q0 : q ≠ 0) (h : ‖q‖ < Real.exp (Real.pi * η / M)) :
    ∃ z : ℂ, -η < z.im ∧ ex (z / (2 * M)) = q := by
  refine ⟨((-(M / Real.pi) : ℝ) : ℂ) * (I * log q), ?_, Eq.trans (congrArg exp ?_) (exp_log q0)⟩
  · have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 q0)).2 h
    rw [lt_div_iff₀ (Nat.cast_pos.2 M0)] at this
    rw [im_ofReal_mul, I_mul_im, log_re, neg_mul, neg_lt_neg_iff, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    linarith
  · push_cast
    calc _ = -(I * I) * ((Real.pi * (Real.pi : ℂ)⁻¹) * (M * (M : ℂ)⁻¹)) * log q := by ring
      _ = _ := by
        rw [I_mul_I, mul_inv_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero), mul_inv_cancel₀ (Nat.cast_ne_zero.2 M0.ne')]
        ring
theorem analytic_local_factorization (euler_derivation_extension : local_analytic_lojasiewicz_inequality) {κ ι : Type} [Fintype κ] [Fintype ι] {F : ι → (κ → ℂ) → ℂ} {h : (κ → ℂ) → ℂ} {S : Set (κ → ℂ)}
    (cS : IsCompact S) (hp : ∀ p ∈ S, (∀ i, AnalyticAt ℂ (F i) p) ∧ AnalyticAt ℂ h p ∧
      ∀ᶠ x in 𝓝 p, (∀ i, F i x = 0) → h x = 0) :
    ∃ (N : ℕ) (C : ℝ), ∀ p ∈ S, ‖h p‖ ≤ 1 → ‖h p‖ ^ N ≤ C * ∑ i, ‖F i p‖ :=
  cS.induction_on (p := fun s => ∃ (N : ℕ) (C : ℝ), ∀ p ∈ s, ‖h p‖ ≤ 1 → ‖h p‖ ^ N ≤ C * ∑ i, ‖F i p‖)
    ⟨0, 0, fun _ h => h.elim⟩ (fun _ _ st ⟨N, C, h⟩ => ⟨N, C, fun p hp => h p (st hp)⟩)
    (fun _ _ ⟨N, C, a⟩ ⟨N', C', b⟩ => ⟨N + N', max C C', fun p hp l => hp.elim
      (fun q => ((pow_le_pow_of_le_one (norm_nonneg _) l (Nat.le_add_right _ _)).trans (a p q l)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      fun q => ((pow_le_pow_of_le_one (norm_nonneg _) l (Nat.le_add_left _ _)).trans (b p q l)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩) fun p q =>
    let ⟨N, C, e⟩ := euler_derivation_extension _ _ F h p (hp p q).1 (hp p q).2.1 (hp p q).2.2
    ⟨_, mem_nhdsWithin_of_mem_nhds e, N, C, fun _ a _ => a⟩
theorem fin {s u Q B y : ℝ} (h : Real.exp (-u) ≤ Q * s) (s0 : 0 ≤ s) (entry_condition : 0 ≤ Q) (frame_residual : 0 ≤ y) (hu : u ≤ B * (1 + y)) :
    Real.exp (-((B + Q) * (1 + y))) ≤ s :=
  calc _ ≤ Real.exp (-u + -Q) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg entry_condition frame_residual])
    _ ≤ Real.exp Q * s * Real.exp (-Q) := (Real.exp_add _ _).trans_le (mul_le_mul_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp Q]) s0)) (Real.exp_pos _).le)
    _ = s := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
theorem exists_uniform_positive_pairing_bound (cn : smooth_continuity_condition_2) (D : IsHypersurfacePresentation) (R : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ D.X, ‖x‖ ≤ R → ε ≤ sum_100 D x := by
  obtain ⟨C, c, g, -⟩ := (cn D).2.2.2.2
  have p : 0 ≤ |C| * (1 + |R|) ^ c := by positivity
  refine ⟨(1 + |C| * (1 + |R|) ^ c)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith), fun x hx l => ?_⟩
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact (g x hx).2.2.2.1.trans (mul_le_mul_of_nonneg_right ((mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self R]) c) (by positivity) (abs_nonneg C)).trans
      (le_add_of_nonneg_left zero_le_one)) (g x hx).1.le)

theorem low (matrix_lattice_of_coprime_level : finite_family_type) (euler_derivation_extension : local_analytic_lojasiewicz_inequality) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : smooth_continuity_condition_2) : polynomial_identity_condition_5 := by
  intro D M ι _ k f a M0 exists_valuation_comparison_family ne
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨η, eta_pos, O, h_loc_24446, h_arg_1771, mv, ext⟩ := matrix_lattice_of_coprime_level D M a a.K M0 a.exists_finite_valuation_cover_2.1 a.exists_finite_valuation_cover_2.2
  choose Θ ana_103 e _ using fun i => ext (k i) (f i) (exists_valuation_comparison_family i)
  let Φ : (Fin a.m ⊕ Fin c.N → ℂ) →L[ℂ] (Fin a.m → ℂ) × complex_coordinate_condition D.n ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.funLeft ℂ ℂ Sum.inl).prod (c.B.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr))
  have r1 : 1 < Real.exp (Real.pi * η / M) := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨N, C, lo⟩ := analytic_local_factorization euler_derivation_extension (F := fun i p => Θ i (Φ p)) (h := fun p => ∏ j, p (.inl j))
    (S := (fun p : (Fin a.m → ℂ) × (Fin c.N → ℂ) => Sum.elim p.1 p.2) '' (closedBall 0 1 ×ˢ (c.cd '' a.K)))
    (((isCompact_closedBall _ _).prod (a.exists_finite_valuation_cover_2.1.image_of_continuousOn (c.ana_103.2.mono a.exists_finite_valuation_cover_2.2))).image
      (continuous_pi fun i => by
        cases i
        exacts [(continuous_apply _).comp continuous_fst, (continuous_apply _).comp continuous_snd])) (by
    rintro _ ⟨⟨q, _⟩, ⟨hq, x, hx, rfl⟩, rfl⟩
    have m : Φ (Sum.elim q (c.cd x)) ∈ ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O :=
      ⟨closedBall_subset_ball r1 hq, h_arg_1771 ⟨x, hx, (c.bij.2 x (a.exists_finite_valuation_cover_2.2 hx)).2.2.symm⟩⟩
    refine ⟨fun i => (ana_103 i _ m).comp (Φ.analyticAt _), Finset.analyticAt_fun_prod _ fun j _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a.m ⊕ Fin c.N => ℂ) (.inl j)).analyticAt _, ?_⟩
    filter_upwards [Φ.continuous.continuousAt.preimage_mem_nhds ((isOpen_ball.prod h_loc_24446).mem_nhds m),
      (c.op.1.preimage (f := fun (p : Fin a.m ⊕ Fin c.N → ℂ) i => p (.inr i)) (by fun_prop)).mem_nhds
        (c.bij.2 x (a.exists_finite_valuation_cover_2.2 hx)).1] with p m v z
    by_contra n
    choose w tez_100 twm_100 using fun j => exists_theta_mem_mul_with_smul_identity M0 (Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ _))
      ((norm_le_pi_norm (Φ p).1 j).trans_lt (mem_ball_zero_iff.1 m.1))
    have hx := (c.bij.1 _ v).1
    have co : D.co D.y₀ (c.pt fun i => p (.inr i)) = (Φ p).2 :=
      (c.bij.2 _ hx).2.2.symm.trans (congrArg _ (c.bij.1 _ v).2)
    have local_congruence_of_intertwining : D.co D.y₀ (c.pt fun i => p (.inr i)) ∈ O := by rw [co]; exact m.2
    obtain ⟨y, tr⟩ := mv _ hx local_congruence_of_intertwining w tez_100
    obtain ⟨i, hi⟩ := ne y tr.1
    exact hi ((e i _ hx local_congruence_of_intertwining w y tez_100 tr).symm.trans (mul_eq_zero_of_left
      ((congrArg (Θ i) (Prod.ext (funext twm_100) co)).trans (z i)) _)))
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := transcendence_under_algebraic_extension a
  obtain ⟨R, hR⟩ := a.exists_finite_valuation_cover_2.1.isBounded.exists_norm_le
  obtain ⟨ε, ε0, h_loc_22067, hε⟩ := exists_uniform_positive_pairing_bound cn D R
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  refine ⟨N * (a.m * 4) * A + |C| / ε ^ ∑ i, k i, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  have index_weight := a.exists_finite_valuation_cover_2.2 hx
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have bracket_quadratic_form_le : ∀ j, ‖ex (I * t j / (2 * M))‖ ≤ 1 := fun j => (norm_ex_imaginary M _).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := t0 j; positivity)))
  have definable_formula_exists_arrays : ∀ j, Real.exp (-(4 * ‖t‖)) ≤ ‖ex (I * t j / (2 * M))‖ := fun j => le_of_le_of_eq (Real.exp_le_exp.2
    (neg_le_neg ((div_le_self (by have := t0 j; positivity) (Nat.one_le_cast.2 M0)).trans (mul_le_mul Real.pi_le_four
      ((le_abs_self _).trans (norm_le_pi_norm t j)) (t0 j) (by norm_num))))) (norm_ex_imaginary M _).symm
  have derivation_coordinate_eq_sum : ε ≤ ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) x‖ := (sq_le_sq₀ ε0.le (norm_nonneg _)).1 (by
    have := analytic_on_complex_ball.Y.low weighted_projectors_mul_inverse a cn im index_weight tr
    nlinarith [hε x index_weight (hR x hx), mul_le_of_le_one_left (sq_nonneg ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) x‖)
      (g y tr.1).2.1])
  have l := lo (Sum.elim (fun j => ex (I * t j / (2 * M))) (c.cd x)) ⟨(_, _), ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 bracket_quadratic_form_le), x, hx, rfl⟩, rfl⟩ ((norm_prod _ _).trans_le
      ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => bracket_quadratic_form_le j).trans_eq Finset.prod_const_one))
  refine fin (u := N * (a.m * (4 * ‖t‖))) ?_ (by positivity) (by positivity) (norm_nonneg _) (by
    nlinarith [mul_le_mul_of_nonneg_left (hA t t0 x hx y tr).1 (by positivity : (0 : ℝ) ≤ N * (a.m * 4))])
  calc _ = (∏ _j : Fin a.m, Real.exp (-(4 * ‖t‖))) ^ N := by
        rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_neg, mul_neg]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        fun j _ => definable_formula_exists_arrays j).trans_eq (norm_prod _ _).symm) N
    _ ≤ _ := l
    _ ≤ |C| * ∑ i, ‖f i y‖ / ε ^ ∑ i, k i := mul_le_mul (le_abs_self C) (Finset.sum_le_sum fun i _ => by
        rw [le_div_iff₀ (pow_pos ε0 _), ← e i x index_weight (h_arg_1771 ⟨x, hx, rfl⟩) _ y (fun j => (neg_lt_zero.2 eta_pos).trans_le (im j)) tr,
          norm_mul, norm_pow, ← (c.bij.2 x index_weight).2.2]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one ε0.le h_loc_22067 (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans (pow_le_pow_left₀ ε0.le derivation_coordinate_eq_sum _)) (norm_nonneg _))
        (by positivity) (abs_nonneg C)
    _ = _ := by rw [← Finset.sum_div]; ring

end finite_scale_index.Z.Moc_103
