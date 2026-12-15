import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

theorem bounded_radical_certificate_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ Hyperbolic_1.exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem germ_embedding_exists : number_field_abs_height_condition := by
  classical
  intro exists_map_of_projective_relations theta_subobject structural_condition_17 density exists_filtered_section_of_degree_zero structural_condition_23 h_arg_4250
  obtain ⟨c0, hc0⟩ := h_arg_4250
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, hlo_168, hp, hbase, h_loc_23680, h_loc_18941⟩ := exists_filtered_section_of_degree_zero (n + 1) X U hU
  have algebraic_coordinates_of_basis := exists_map_of_projective_relations.germ (n + 1) U.Ω C hlo_168
  have hdom : ∀ x : U.Ω, x ∈ C.prime_quotient_substitution_relations := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.DifferentiablePointGerm h → Continuous h := by
    intro h hh
    have h1 := (algebraic_coordinates_of_basis.smooth ℂ h (algebraic_coordinates_of_basis.integral_of_derivation_valuation_bounds h hh).1).1
    have h2 : C.prime_quotient_substitution_relations = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have tan_101 : ∀ x : X, 0 ≤ sq_le_sum_norm_pow_sq g x := fun x => bounded_radical_certificate_nonneg _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + sq_le_sum_norm_pow_sq g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).paired_integrals_eq_diagonal fun x => ‖f x‖ₑ ^ 2 * (U.slice a).vanishing_of_torsion_vanishing g c m x).toNNReal
    with hM
  have h_loc_22876 : ∀ k, C.AnalyticPlurisubharmonicFunction (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.prime_quotient_substitution_relations, ∃ ψ : Hyperbolic_1.Space_1 (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ Hyperbolic_1.mem_weight_subgroup_of_block_diagonal ψ (C.p x) v := by
      intro x hx
      let G : Hyperbolic_1.Space_1 (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (algebraic_coordinates_of_basis.integral_of_derivation_valuation_bounds (fun y : U.Ω => g i y) ((h_loc_23680 (g i)).1 (hg i))).2.1 x hx
      have L1 := (structural_condition_17 (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (structural_condition_17 (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic_1.exists_bounded_radical_certificate (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [algebraic_coordinates_of_basis.eventually_section_compatible x hx] with ξ hξ
        simp only [Function.comp_apply, φ, AuxiliaryPolynomialBounds.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic_1.exists_bounded_radical_certificate (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : Hyperbolic_1.Space_1 (n + 1) =>
            Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (exists_map_of_projective_relations.second.second_derivative_rule (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (exists_map_of_projective_relations.second.second_derivative_rule (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have spe_100 := (exists_map_of_projective_relations.second.second_derivative_rule (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 spe_100
        rw [spe_100, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ Hyperbolic_1.mem_weight_subgroup_of_block_diagonal (φ k ∘ C.sec x) (C.p x) v
      rw [(exists_map_of_projective_relations.second.real_function_condition (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l exists_compatible_local_transform x
    simp only [φ]
    have := tan_101 (x : X)
    gcongr
  have h_loc_20222 : C.auxiliary_function_condition a fun x => f x := (structural_condition_23 n X U C a hp).1 f hf.1
  have eval2_smul_of_is_homogeneous : ∀ k, C.auxiliary_weight a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((structural_condition_23 n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).vanishing_of_torsion_vanishing g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x) := by
      have := bounded_radical_certificate_nonneg (C.p x); linarith
    have hd := density (f x) (sq_le_sum_norm_pow_sq g (x : X)) c (1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x)) m (tan_101 x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + sq_le_sum_norm_pow_sq g (x : X)) +
            m * Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, AuxiliaryPolynomialBounds.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + sq_le_sum_norm_pow_sq g (x : X)) +
              m * Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing, BoundaryClosedFlags.slice]
          rw [← hp x]
          have h1 := (theta_subobject n a).1 (C.p x)
          have h2 := bounded_radical_certificate_nonneg (Fin.tail (C.p x) : Hyperbolic_1.Space_1 n)
          have h3 : Hyperbolic_1.exists_bounded_radical_certificate (Fin.tail (C.p x) : Hyperbolic_1.Space_1 n) ≤
              Hyperbolic_1.exists_bounded_radical_certificate (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', h_arg_11962, h_arg_7102, h_arg_1412⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M hlo_168 hbase h_loc_22876 hanti h_loc_20222 eval2_smul_of_is_homogeneous
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have h_ne_zero_818 : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have h_cont_98 := hcont F' h_arg_11962
  have mem_bot_of_is_algebraic : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((h_loc_23680 (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => sq_le_sum_norm_pow_sq g (x : X) := by
    simp only [sq_le_sum_norm_pow_sq, Hyperbolic_1.exists_bounded_radical_certificate]
    exact continuous_finsetSum _ fun i _ => ((mem_bot_of_is_algebraic i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact hlo_168.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x) := by
      have := bounded_radical_certificate_nonneg (C.p x); linarith
    have hd := density (F' x) (sq_le_sum_norm_pow_sq g (x : X)) c (1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x)) (m + 1) (tan_101 x) hc ht
    have h_loc_24208 : F x = F' x := congrFun h_ne_zero_818 x
    rw [h_loc_24208]
    simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing]
    rw [← hp x, ← hd]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + sq_le_sum_norm_pow_sq g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [AuxiliaryPolynomialBounds.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x from
        funext fun x => by rw [← congrFun h_ne_zero_818 x]]
    simp only [BoundaryClosedFlags.vanishing_of_torsion_vanishing]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (sq_le_sum_norm_pow_sq g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + Hyperbolic_1.exists_bounded_radical_certificate (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [Hyperbolic_1.exists_bounded_radical_certificate]
      fun_prop
    exact (h_cont_98.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + Hyperbolic_1.exists_bounded_radical_certificate a) *
        (U.slice a).paired_integrals_eq_diagonal fun x => ‖f x‖ₑ ^ 2 * (U.slice a).vanishing_of_torsion_vanishing g c m x := by
    rw [h_loc_18941 _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := h_arg_1412
  refine ⟨F, ⟨(h_loc_23680 F).2 (by rw [h_ne_zero_818]; exact h_arg_11962), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨h_mem_1366, hx0⟩ := hx
  have := h_arg_7102 ⟨x, h_mem_1366⟩ (hdom _) (by
    rw [hp]
    simp only [exists_monic_annihilator_of_commute]
    exact sub_eq_zero.mpr hx0)
  simp [F, h_mem_1366]
  exact this

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
