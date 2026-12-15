import P.DeterminantProductEquationsAdd_M23005
import P.BaseOfValuationConditions_M50873
import P.ThetaFourierAverage_M18663
import P.NormThetaTermAtZero_M62836
import P.NormWeightedDegreeLe_M13715
import P.ExistsSurjectiveResidueMap_M44222

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open w_arith.AbelianHeights_1 Matrix Complex MvPolynomial SiegelGeometry
open SiegelGeometry.SchemeSetting_1 (exi_103 exists_integral_adjoint_separator toScaledLaurentMonomialData)

variable {g M : ℕ}

theorem theta_multiderivative_translation (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℝ) (z : Fin g → ℂ) :
    filtered_prime_power_condition τ x z = ex (is_term_grouped_coefficients x ⬝ᵥ box_divisibility_of_separation x / 2) * theta_multiderivative_term 0 τ (fun j => -x (.inr j)) (box_divisibility_of_separation x + z) := by
  rw [filtered_prime_power_condition, theta_multiderivative_term, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = exists_bounded_integer_scaling n - is_term_grouped_coefficients x := by
    funext j; simp [exists_bounded_integer_scaling, is_term_grouped_coefficients, sub_eq_add_neg]
  rw [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, one_mul, theta_series_lattice_term, hu, theta_series_term_1, ex, ex, ← exp_add]
  congr 1; ring

theorem theta_value_transform [NeZero M] (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) (z : Fin g → ℂ) :
    filtered_prime_power_condition τ (fun i => ((c i : ℕ) : ℝ) / M) z = exists_integral_adjoint_separator c * the_102 M τ z (exi_103 c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((exi_103 c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases SchemeSetting_1.fin_neg_val_add_val (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [theta_multiderivative_translation, e, theta_multiderivative_term_periodic]
  congr 1
  · rw [exists_integral_adjoint_separator]
    congr 1
    simp only [dotProduct, box_divisibility_of_separation, is_term_grouped_coefficients]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : box_divisibility_of_separation (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((exi_103 c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [box_divisibility_of_separation, add_comm]
    rw [hb]
    simp [weighted_degree_1, theta_series_lattice_term]

theorem theta_coordinates_shift [NeZero M] {τ : WittCoordinateLift g} (hτ : τ.IsSymm) (y : power_series_order_ideal g → ℝ) :
    toScaledLaurentMonomialData (exi_113 M τ y) = ex (-(is_term_grouped_coefficients y ⬝ᵥ shifted_cyclic_ratio τ y) / 2) • theta_coordinates M τ (shifted_cyclic_ratio τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := exi_103.surjective c
  refine mul_left_cancel₀ (SchemeSetting_1.first_period_ne_zero_of_im_div_pos i) ?_
  rw [SchemeSetting_1.separator_mul_transformed_coordinate, exi_113, symmetric_theta_factorization hτ, theta_value_transform, mul_left_comm]; rfl

theorem theta_coordinates_differential_injective (hM : 0 < M) (h2 : 2 ∣ M) {τ : WittCoordinateLift g} (hτ : Siegel_1 τ) : ContDiff ℂ 1 (theta_coordinates M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • theta_coordinates M τ z + fderiv ℂ (theta_coordinates M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => matrix_differential_property g M τ c hτ
  refine ⟨?_, fun z s v wed_100 => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := polynomial_elimination g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : upper_triangular_indices g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, upper_triangular_deformation, theta_coordinates] using this
  · have hl := Fintype.linearIndependent_iff.1 (w_arith.AbelianHeights_1.CoordinateMap.linear_independence_condition_holds g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← wed_100]
        congr 1
        ext c
        have e1 : fderiv ℂ (theta_coordinates M τ) z v c =
            fderiv ℂ (fun w => the_102 M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => the_102 M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] Der_100 g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem homogeneous_vanishing_of_theta (hF : zilber_pink_height_bound_1) (hM : 0 < M) (h2 : 2 ∣ M) {τ : WittCoordinateLift g} (hτ : Siegel_1 τ) (x : Der_100 g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (Der_100 g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (theta_coordinates M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • theta_coordinates M τ z := by
  classical
  obtain ⟨hs, h_loc_14159⟩ := theta_coordinates_differential_injective hM h2 hτ
  obtain ⟨k, hrel⟩ := SchemeSetting_1.exists_integral_polynomial_relation g M hM
  replace hrel := hrel τ hτ
  have eva_108 := fun z => CoordinateMap.differentiability_holds g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : power_series_order_ideal g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      theta_coordinates M τ z = κ • theta_coordinates M τ (shifted_cyclic_ratio τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := shifted_cyclic_ratio_surjective hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : power_series_order_ideal g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : shifted_cyclic_ratio τ y = shifted_cyclic_ratio τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • complex_of_integer_vector (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ complex_of_integer_vector fun j => -l (.inr j) := by
      have e1 : box_divisibility_of_separation y = box_divisibility_of_separation (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • complex_of_integer_vector fun j => l (.inl j) := by
        funext j; simp [box_divisibility_of_separation, complex_of_integer_vector]; ring
      have e2 : is_term_grouped_coefficients y = is_term_grouped_coefficients (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • complex_of_integer_vector fun j => -l (.inr j) := by
        funext j; simp [is_term_grouped_coefficients, complex_of_integer_vector]; ring
      rw [shifted_cyclic_ratio, shifted_cyclic_ratio, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, theta_coordinates, SchemeSetting_1.theta_quasiperiod_double_level hM hτ.1, SchemeSetting_1.theta_period_double_level hM hτ.1]; rfl⟩
  have bounded_integral_weighted_coeff : Continuous (shifted_cyclic_ratio τ) := by unfold shifted_cyclic_ratio box_divisibility_of_separation is_term_grouped_coefficients; fun_prop
  generalize theta_coordinates M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (ValuedEmbeddingAgreement.con_100 φ) := by unfold ValuedEmbeddingAgreement.con_100; fun_prop
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (Set.range (ValuedEmbeddingAgreement.con_100 φ)) := by
    haveI : CompactSpace (Set.Icc (0 : power_series_order_ideal g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := Der_100 g M → ℂ)
      {p : (Der_100 g M → ℂ) × Set.Icc (0 : power_series_order_ideal g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (shifted_cyclic_ratio τ p.2) a * p.1 b = φ (shifted_cyclic_ratio τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [ValuedEmbeddingAgreement.con_100, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (eva_108 (shifted_cyclic_ratio τ y))
      exact ⟨(_, _), (ValuedEmbeddingAgreement.eq_smul_of_cross_mul ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (ValuedEmbeddingAgreement.con_100 φ)) ↔ ∀ q, eval (ValuedEmbeddingAgreement.con_100 φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (ValuedEmbeddingAgreement.con_100 φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := ValuedEmbeddingAgreement.exists_product_ne_zero Finset.univ (fun (b : Bool) w => eval (ValuedEmbeddingAgreement.con_100 φ w) (cond b p q))
      (fun b => by
        have := (ValuedEmbeddingAgreement.differentiable_mv_polynomial_eval (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra hlo_118
        refine hc R hlo_118 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (Der_100 g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (Der_100 g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, local_pair_relation, h_arg_1813, is_analytic_over⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine local_pair_relation (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := ValuedEmbeddingAgreement.aeval_rat_mul_of_int_homogeneous h_arg_1813 w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [is_analytic_over, mul_zero] at this
      rw [← this]
      change eval (ValuedEmbeddingAgreement.con_100 φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => nonvanishing_on_closed_ball_of_frequently.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [ValuedEmbeddingAgreement.con_100, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := ValuedEmbeddingAgreement.con_100 φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨ValuedEmbeddingAgreement.con_100 φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v wed_100 => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using wed_100
      obtain ⟨e1, e2⟩ := h_loc_14159 _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        SchemeSetting_1.homogeneous_coefficient_transform p _ (fun s => by simpa only [ValuedEmbeddingAgreement.con_100] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem polynomial_condition_of_arithmetic_action (hF : zilber_pink_height_bound_1) : analytic_continuation_hypothesis_1 := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := theta_coordinates_shift (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, eval_sum_smul_basis⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact CoordinateMap.differentiability_holds g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (ex_pow_succ_ne_zero _))
  · have h1 := congrArg toScaledLaurentMonomialData eval_sum_smul_basis
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (ex_pow_succ_ne_zero _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := finite_matrix_relation_condition_holds CoordinateMap.exists_double_period_of_theta_data_equivalent
      CoordinateMap.differentiability_holds g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (ex_pow_succ_ne_zero _)) hs) (ex_pow_succ_ne_zero _), h1⟩
    refine ⟨Sum.elim q (-p), shifted_cyclic_ratio_injective hτ ?_⟩
    rw [h3, shifted_cyclic_ratio_add]
    congr 1
    funext j
    simp [shifted_cyclic_ratio, box_divisibility_of_separation, is_term_grouped_coefficients, weierstrass_uniformization_point, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, h_loc_14159⟩ := theta_coordinates_differential_injective hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => shifted_cyclic_ratio τ y + t • shifted_cyclic_ratio τ η) (shifted_cyclic_ratio τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (shifted_cyclic_ratio τ η)).const_add (shifted_cyclic_ratio τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := theta_coordinates M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (shifted_cyclic_ratio τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((is_term_grouped_coefficients y + t • is_term_grouped_coefficients η) ⬝ᵥ (shifted_cyclic_ratio τ y + t • shifted_cyclic_ratio τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((is_term_grouped_coefficients y + t • is_term_grouped_coefficients η) ⬝ᵥ (shifted_cyclic_ratio τ y + t • shifted_cyclic_ratio τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine eq_zero_of_shifted_cyclic_ratio_eq_zero hτ ((smul_eq_zero.1 (h_loc_14159 (shifted_cyclic_ratio τ y) (κ - s * ex (-(is_term_grouped_coefficients y ⬝ᵥ shifted_cyclic_ratio τ y) / 2))
      (ex (-(is_term_grouped_coefficients y ⬝ᵥ shifted_cyclic_ratio τ y) / 2) • shifted_cyclic_ratio τ η) (funext fun c => ?_)).2).resolve_left (ex_pow_succ_ne_zero _))
    obtain ⟨i, rfl⟩ := exi_103.surjective c
    have analytic_complexity_bound := ((d3.mul (hasDerivAt_pi.1 d1 (exi_103 i))).const_mul (exists_integral_adjoint_separator i)).comp_ofReal (z := 0)
    have e1 : ∀ w, exi_113 M τ w i = exists_integral_adjoint_separator i * (ex (-(is_term_grouped_coefficients w ⬝ᵥ shifted_cyclic_ratio τ w) / 2) * theta_coordinates M τ (shifted_cyclic_ratio τ w) (exi_103 i)) :=
      fun w => by rw [← SchemeSetting_1.separator_mul_transformed_coordinate (exi_113 M τ w), e]; rfl
    have valuation_bound_of_zero_free_polydisc := hd i
    simp only [e1, grouped_coefficients_add, complexify_real_smul, shifted_cyclic_ratio_add, shifted_cyclic_ratio_real_smul] at valuation_bound_of_zero_free_polydisc
    have derivation_six_eq_zero := valuation_bound_of_zero_free_polydisc.unique analytic_complexity_bound
    simp only [Function.comp_apply, zero_smul, add_zero] at derivation_six_eq_zero
    refine mul_left_cancel₀ (SchemeSetting_1.first_period_ne_zero_of_im_div_pos i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -derivation_six_eq_zero
  · obtain ⟨s, z, h1⟩ := homogeneous_vanishing_of_theta hF hM h2 hτ (toScaledLaurentMonomialData x) (fun h0 => hx (SchemeSetting_1.relation_witness_map_injective (by rw [h0, map_zero])))
      fun k P hP wed_100 => by
        obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := ValuedEmbeddingAgreement.is_form_of_homogeneous_eval_comp hP (toScaledLaurentMonomialData (g := g) (M := M))
        refine (complex_auxiliary_function_1 x).trans (h k Q hQ fun y => (complex_auxiliary_function_1 _).symm.trans ?_)
        show eval (toScaledLaurentMonomialData (exi_113 M τ y)) P = 0
        rw [e, ValuedEmbeddingAgreement.aeval_rat_mul_of_int_homogeneous hP, wed_100, mul_zero]
    obtain ⟨y, rfl⟩ := shifted_cyclic_ratio_surjective hτ z
    have h3 : x = (s / ex (-(is_term_grouped_coefficients y ⬝ᵥ shifted_cyclic_ratio τ y) / 2)) • exi_113 M τ y :=
      SchemeSetting_1.relation_witness_map_injective (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (ex_pow_succ_ne_zero _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end is_admissible_matrix.B
