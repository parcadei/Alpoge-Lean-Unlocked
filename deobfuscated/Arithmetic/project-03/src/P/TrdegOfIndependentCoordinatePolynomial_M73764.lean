import P.FieldRangeLeOfRatiosGenerate_M71913
import P.AnalyticOnNhdOfDifferentiableOn_M11525
import P.ExAdd_M92845

namespace ComplexArithmetic.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem differentiable_matrix_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_mem_2487 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, Adj_101 (Ω u)) : AnalyticOnNhd ℂ (fun u => exists_aeval_compatible_specialization (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold exists_aeval_compatible_specialization
  refine analytic_on_nhd_tsum_of_locally_summable hU (fun l => ?_) fun u hu => ?_
  · refine differentiable_ex_2.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (h_mem_2487 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := exists_pos_lower_bound_of_pos_def (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((h_mem_2487 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_lattice_exp_neg.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact theta_exponential_norm_le (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem differentiable_period_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_mem_2487 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, Adj_101 (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => weierstrass_root_parameters m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => eve_101 (Ω u) (field_range_le_of_ratios_generate b) i) U := by
    intro i
    simp only [eve_101, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (h_mem_2487 i j).mul_const _).add_const _
  unfold weierstrass_root_parameters
  refine AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable_on_1 hU ?_) (differentiable_matrix_family hU h_mem_2487 ?_ h)
  · refine differentiable_ex_2.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem Adj_101.exists_continuous_linear_equiv_uniformization (h : Adj_101 Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = eve_101 Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := eve_101 Ω
      map_add' := scale_estimate_add
      map_smul' := fun c a => by
        rw [scale_estimate_real_smul]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : eve_101 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← im_mul_vec_real_1]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [eve_101, complex_of_rooted_direction_system] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [eve_101, h2, complex_of_rooted_direction_system, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem period_uniformization_comp (k : ℝ) (a b : V n) (F : V n → ℂ) :
    trdeg_of_independent_coordinate_polynomials k a (trdeg_of_independent_coordinate_polynomials k b F) = ex (k * sym b a) • trdeg_of_independent_coordinate_polynomials k (a + b) F := by
  funext x
  simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, sym_add_left_1,
    sym_add_right_2, add_assoc x]
  congr 2
  push_cast; ring

theorem DifferentiablePointGerm.trdeg_of_independent_coordinate_polynomials (h : Adj_101 Ω) (hF : DifferentiablePointGerm Ω k F) (b : V n) : DifferentiablePointGerm Ω k (trdeg_of_independent_coordinate_polynomials k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (complex_of_rooted_direction_system b.1 ⬝ᵥ z) + complex_of_rooted_direction_system b.1 ⬝ᵥ eve_101 Ω b)) * f (z + eve_101 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiable_ex_2.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.trdeg_of_independent_coordinate_polynomials]
    rw [e, scale_estimate_add, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
    congr 2
    rw [Prod.fst_add, transcendence_estimate_add, add_dotProduct, dotProduct_add, dotProduct_add,
      pairing_eq_dot_product_add h.1 a b, sym_swap a b]
    push_cast; ring

theorem DifferentiablePointGerm.continuous_of_power_perturbation_bound (hF : DifferentiablePointGerm Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (eve_101 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiable_ex_2.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, complex_of_rooted_direction_system]; fun_prop

theorem DifferentiablePointGerm.add {G : V n → ℂ} (hF : DifferentiablePointGerm Ω k F) (hG : DifferentiablePointGerm Ω k G) : DifferentiablePointGerm Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem DifferentiablePointGerm.smul (hF : DifferentiablePointGerm Ω k F) (c : ℂ) : DifferentiablePointGerm Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem DifferentiablePointGerm.mul_ne_zero_of_regular (h : Adj_101 Ω) {k' : ℝ} {G : V n → ℂ} (hF : DifferentiablePointGerm Ω k F) (hG : DifferentiablePointGerm Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have period_pairing_add_left_1 : f (eve_101 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [ex_ne_zero_2, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_on_nhd_of_differentiable_on_1 isOpen_univ hg.differentiableOn
  have exi_115 : g =ᶠ[nhds (eve_101 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne period_pairing_add_left_1] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) exi_115
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem DifferentiablePointGerm.witt_filtration_finset_prod (h : Adj_101 Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, Adj_101 (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, DifferentiablePointGerm (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, eve_101 (W i) (T i a) = M i *ᵥ eve_101 Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    DifferentiablePointGerm Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (complex_of_rooted_direction_system (T i a).1 ᵥ* M i) - (k : ℂ) • complex_of_rooted_direction_system a.1
  have wed_100 : ∀ a b, v a ⬝ᵥ eve_101 Ω b =
      ∑ i, (l i : ℂ) * (complex_of_rooted_direction_system (T i a).1 ⬝ᵥ eve_101 (W i) (T i b)) - k * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ eve_101 Ω b = v b ⬝ᵥ eve_101 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [wed_100, wed_100, pairing_eq_dot_product_add h.1 a b]
    simp only [fun i => pairing_eq_dot_product_add (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (eve_101 Ω a) = v a ⬝ᵥ eve_101 Ω a := by
    intro a
    change _ = ∑ j, v a j * eve_101 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiable_ex_2.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← ex_sum, ← mul_assoc, ← ex_add, hq, wed_100]
    simp only [hM]
    congr 2
    ring

theorem Adj_101.integral_of_derivation_valuation_bounds (h : Adj_101 Ω) : DifferentiablePointGerm Ω 1 (EvenAutomorphicFunctionConditions Ω) := by
  refine ⟨exists_aeval_compatible_specialization Ω, ?_, fun a => by simp [EvenAutomorphicFunctionConditions]⟩
  have := differentiable_matrix_family (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem Adj_101.lattice_action_eq_sign_smul (h : Adj_101 Ω) (l : (n → ℤ) × (n → ℤ)) :
    trdeg_of_independent_coordinate_polynomials 1 (exists_kernel_vector_or_bounded_multiplier l) (EvenAutomorphicFunctionConditions Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • EvenAutomorphicFunctionConditions Ω := by
  funext a
  simp only [trdeg_of_independent_coordinate_polynomials, EvenAutomorphicFunctionConditions, Pi.smul_apply, smul_eq_mul]
  rw [scale_estimate_add, theta_lattice_translate_1 h.1, ← ex_int_eq_neg_one_zpow, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ex_add, ← ex_add, ← ex_add]
  congr 2
  have e : complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) =
      complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [eve_101, dotProduct_add]; simp [complex_of_rooted_direction_system, exists_kernel_vector_or_bounded_multiplier, dotProduct]
  rw [Prod.fst_add, transcendence_estimate_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    pairing_eq_dot_product_add h.1 a (exists_kernel_vector_or_bounded_multiplier l), sym_swap a (exists_kernel_vector_or_bounded_multiplier l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem automorphic_norm_neg (a : V n) : EvenAutomorphicFunctionConditions Ω (-a) = EvenAutomorphicFunctionConditions Ω a := by
  simp only [EvenAutomorphicFunctionConditions, scale_estimate_neg, theta_neg, Prod.fst_neg, valuation_estimate_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem Adj_101.four_tuple_congr (h : Adj_101 Ω) (m : ℕ) (a : V n) :
    exi_110 m Ω a = ex (m ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) • weierstrass_root_parameters m Ω (eve_101 Ω a) := by
  funext b
  simp only [exi_110, weierstrass_root_parameters, trdeg_of_independent_coordinate_polynomials, EvenAutomorphicFunctionConditions, Pi.smul_apply, smul_eq_mul]
  have e := pairing_eq_dot_product_add h.1 ((m : ℝ) • a) (field_range_le_of_ratios_generate b)
  rw [scale_estimate_add, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, Prod.fst_add,
    transcendence_estimate_add, add_dotProduct, dotProduct_add, dotProduct_add, e,
    sym_swap ((m : ℝ) • a) (field_range_le_of_ratios_generate b), scale_estimate_real_smul, Prod.smul_fst, valuation_estimate_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem Adj_101.even_theta_lattice_translate (h : Adj_101 Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    exi_110 m Ω (a + exists_kernel_vector_or_bounded_multiplier l) = ex (m ^ 2 * sym a (exists_kernel_vector_or_bounded_multiplier l)) • exi_110 m Ω a := by
  funext b
  have e1 : (m : ℝ) • exists_kernel_vector_or_bounded_multiplier l = exists_kernel_vector_or_bounded_multiplier ((m : ℤ) • l) := by
    ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have spe_100 := congrFun (h.lattice_action_eq_sign_smul ((m : ℤ) • l)) ((m : ℝ) • a + field_range_le_of_ratios_generate b)
  rw [e2, one_smul, ← e1] at spe_100
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • field_range_le_of_ratios_generate b = exists_kernel_vector_or_bounded_multiplier (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [exists_kernel_vector_or_bounded_multiplier, field_range_le_of_ratios_generate] <;> field_simp
      exact ⟨_, by rw [← sym_smul_left_2, this, lattice_embedding_pairing]⟩
  simp only [exi_110, trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul] at spe_100 ⊢
  rw [← spe_100, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← ex_add,
    ← ex_add]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← ex_even_int N, ← ex_add]
  congr 1
  simp only [sym_add_right_2, sym_smul_left_2, sym_smul_right,
    sym_swap a (exists_kernel_vector_or_bounded_multiplier l), sym_swap (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l)]
  have : (N : ℂ) = (m : ℂ) * (sym (field_range_le_of_ratios_generate b) (exists_kernel_vector_or_bounded_multiplier l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_rat : Dense {a : V n | IsRat a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [exists_kernel_vector_or_bounded_multiplier] <;> field_simp

end ComplexArithmetic.K
