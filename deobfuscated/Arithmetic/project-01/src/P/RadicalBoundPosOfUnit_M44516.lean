import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

private lemma directional_derivative_add_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + a * h z) y v = mem_weight_subgroup_of_block_diagonal f y v + a * mem_weight_subgroup_of_block_diagonal h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h_le_3732 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, h_le_3732] with z hfz h_loc_20866
    rw [fderiv_fun_add hfz (h_loc_20866.const_mul a), fderiv_const_mul h_loc_20866]
  have transformed_vector_eigenvalue : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_diff_78 : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_diff_48 : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := h_diff_78.const_smul a
  unfold mem_weight_subgroup_of_block_diagonal
  rw [heq.fderiv_eq, fderiv_fun_add transformed_vector_eigenvalue h_diff_48, fderiv_fun_const_smul h_diff_78]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma directional_form_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal h y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [hfh.fderiv.fderiv_eq]

private lemma directional_form_add_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => f z + b) y v = mem_weight_subgroup_of_block_diagonal f y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma smooth_inner_product_bound {k : ℕ} : ContDiff ℝ ∞ (sum_100 : (Fin k → Space_1 N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → Space_1 N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → Space_1 N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Space_1 N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Space_1 N) b)
  have dif_105 : ContDiff ℝ ∞ fun B : Fin k → Space_1 N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp dif_105

private lemma cont_diff_radical_certificate : ContDiff ℝ ∞ (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma analytic_at_first_jet_vectors {χ : Space_1 n → Space_1 N} {U : Set (Space_1 n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : Space_1 n} (ht : t ∈ U) : AnalyticAt ℂ (first_jet_vectors χ) t := by
  rw [show first_jet_vectors χ = fun x i => first_jet_vectors χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [first_jet_vectors] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (Space_1 N) (drop_nonpos_of_zero_direction j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (Space_1 N) (drop_nonpos_of_zero_direction j)).analyticAt _ |>.comp h1
    simpa [first_jet_vectors] using h2

private lemma log_norm_sq_mixed_derivative_zero (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → Space_1 1 := fun z _ => g z with h_loc_7129
  have h_mem_309 : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have eva_108 : G y ≠ 0 := fun h => hy (congrFun h 0)
  have h_loc_16538 : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : exists_bounded_radical_certificate (G y) ≠ 0 := by simp [exists_bounded_radical_certificate, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (exists_bounded_radical_certificate x)) (G y) := h_loc_16538.contDiffAt.log hpos
  have h_loc_24996 : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : Space_1 1 => Real.log (exists_bounded_radical_certificate x)) ∘ G := by
    funext z; simp [exists_bounded_radical_certificate, G]
  rw [h_loc_24996, hL.2.1 E (Space_1 1) (fun x => Real.log (exists_bounded_radical_certificate x)) G y v hcd h_mem_309, ((hG 1 0).2 (G y) eva_108).2 _ |>.1]
  simp only [measurable_fiber_integral_sum, exists_bounded_radical_certificate, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring


private lemma analytic_at_mv_polynomial_eval_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Space_1 N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma coordinate_representation_sum_smul {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N)
    (a : Fin m → ℂ) (c : Fin m → Space_1 R) : coordinate_representation_binop σ y (∑ k, a k • c k) = ∑ k, a k • coordinate_representation_binop σ y (c k) := by
  funext l
  simp only [coordinate_representation_binop, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma analytic_at_specialization (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → Space_1 N} {c : E → Fin n → Space_1 C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.specialization_at_marked_point (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.specialization_at_marked_point] using analytic_at_mv_polynomial_eval_1 hX (C.euler a)
  · simp only [Pair.specialization_at_marked_point, Fin.cons_succ, coordinate_representation_binop]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analytic_at_mv_polynomial_eval_1 hX _)

private lemma dual_tangent_family_change_of_basis (hG : PrimeFamilyEstimates) (C : Pair N n) {y : Space_1 N} {c : Fin n → Space_1 C.R}
    (D : Space_1 n →L[ℂ] Space_1 N) (hc : C.Dua_100 y c) (hD : ∀ j, coordinate_representation_binop C.field y (c j) = D (drop_nonpos_of_zero_direction j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.Dua_100 y (fun j => ∑ k, M j k • c k) ∧ (∀ j, coordinate_representation_binop C.field y (∑ k, M j k • c k) = D (M j)) ∧
      sum_100 (C.specialization_at_marked_point y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * sum_100 (C.specialization_at_marked_point y c) := by
  have h_loc_17611 : ∀ i, D (M i) = ∑ k, M i k • D (drop_nonpos_of_zero_direction k) := by
    intro i
    have : M i = ∑ k, M i k • drop_nonpos_of_zero_direction k := by
      ext l
      simp [drop_nonpos_of_zero_direction, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have h_loc_22623 : C.specialization_at_marked_point y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.specialization_at_marked_point y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.specialization_at_marked_point, Fin.sum_univ_succ]
    · simp [M', Pair.specialization_at_marked_point, Fin.sum_univ_succ, coordinate_representation_sum_smul]
  have dif_105 : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, coefficient_linear_map_3⟩ := (hG C.P (n + 1)).1 (C.specialization_at_marked_point y c)
  have h_loc_3952 : sum_100 (C.specialization_at_marked_point y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * sum_100 (C.specialization_at_marked_point y c) := by
    rw [h_loc_22623, coefficient_linear_map_3 M', dif_105]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, h_loc_3952⟩
  · have h0 : 0 < sum_100 (C.specialization_at_marked_point y c) := hpos.2 hc.2
    have first_period_eq : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [h_loc_3952]; positivity)
  · rw [coordinate_representation_sum_smul, h_loc_17611]
    simp only [hD]

private lemma specialized_bound_le_admissible {C : ConeMatrixWitness N n} {δ D : ℝ} {z : Space_1 N} (hD : ∀ φ, C.field_point_and_mordell_bounds δ φ → -D ≤ φ z)
    {φ : Space_1 N → ℝ} (hφ : C.field_point_and_mordell_bounds δ φ) : C.specialize_arithmetic_bound δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma neg_le_specialized_bound (hS : bombieri_lang_height_condition_3) {C : ConeMatrixWitness N n} {δ D : ℝ} (hn : 0 < n) {z : Space_1 N}
    (hD : ∀ φ, C.field_point_and_mordell_bounds δ φ → -D ≤ φ z) : -D ≤ C.specialize_arithmetic_bound δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma exists_near_specialized_bound (hS : bombieri_lang_height_condition_3) {C : ConeMatrixWitness N n} {δ : ℝ} (hn : 0 < n) (z : Space_1 N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ z < C.specialize_arithmetic_bound δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.field_point_and_mordell_bounds δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩


private def local_analytic_bound (C : Pair N n) (δ : ℝ) (χ : Space_1 n → Space_1 N) (c : Space_1 n → Fin n → Space_1 C.R)
    (g : Space_1 n → ℂ) (s : Space_1 n) : ℝ :=
  (1 + δ) * Real.log (sum_100 (C.specialization_at_marked_point (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (exists_bounded_radical_certificate (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  unfold exists_bounded_radical_certificate
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma analytic_jet_combination (hG : PrimeFamilyEstimates) {C : Pair N n} {δ : ℝ} {U : Set (Space_1 n)}
    {χ : Space_1 n → Space_1 N} {c : Space_1 n → Fin n → Space_1 C.R} {g : Space_1 n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : Space_1 n} (hs : s ∈ U)
    (hb : C.Dua_100 (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (local_analytic_bound C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.specialization_at_marked_point (χ s) (c s)) s :=
    ((analytic_at_specialization C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_loc_20745 : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_loc_3952 : 0 < sum_100 (C.specialization_at_marked_point (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have h_loc_16538 : 0 < exists_bounded_radical_certificate (χ s) := radical_bound_pos_of_unit hb.1.1
  unfold local_analytic_bound
  exact ((contDiffAt_const.mul ((smooth_inner_product_bound.contDiffAt.comp s hV).log h_loc_3952.ne')).sub
    (contDiffAt_const.mul ((cont_diff_radical_certificate.contDiffAt.comp s hX).log h_loc_16538.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s h_loc_20745).log (by simp [hgs])))

private lemma analytic_chart_of_differential_exactness (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ}
    {U : Set (Space_1 n)} {χ : Space_1 n → Space_1 N} {c : Space_1 n → Fin n → Space_1 C.R} {g : Space_1 n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.Dua_100 (χ t) (c t) ∧ g t ≠ 0) {φ : Space_1 N → ℝ} (hφ : field_point_condition φ)
    {ψ' : Space_1 n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : Space_1 n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + local_analytic_bound C.toPair δ χ c g s = ψ' s) (v : Space_1 n) :
    C.gram_form_eq_quadratic_of_sum δ φ (χ t₀) (fderiv ℂ χ t₀ v) = mem_weight_subgroup_of_block_diagonal ψ' t₀ v := by
  set L : ℂ → Space_1 n := fun ζ => t₀ + ζ • v with h_loc_21268
  have h_mem_1355 : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h_lt_325 : L 0 = t₀ := by simp [h_loc_21268]
  have h_loc_13903 : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have h_le_7039 : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := h_mem_1355.continuousAt.tendsto; rwa [h_lt_325] at this
  have h_analytic_11 : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← h_lt_325] at this; exact this.comp h_mem_1355
  have extension_size_le : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← h_lt_325] at this; exact this.comp h_mem_1355
  have h_loc_9176 : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.Dua_100 ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [h_le_7039 (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, h_loc_1296⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 h_analytic_11 extension_size_le h_loc_9176
  have h_loc_24386 : (χ ∘ L) 0 = χ t₀ := by simp [h_lt_325]
  have h_mem_828 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have h_loc_9567 : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (h_loc_9567.comp_hasDerivAt_of_eq 0 h_loc_13903 h_lt_325.symm).deriv
  rw [h_loc_24386, h_mem_828] at h_loc_1296
  rw [← h_loc_1296]
  have hloc : (fun ζ => C.box_approximation_bound δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [h_le_7039 heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.box_approximation_bound] at hζ ⊢
    unfold local_analytic_bound at hζ
    linarith
  have h_mem_2490 : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← h_lt_325] at this; exact this.comp h_mem_1355
  have h_loc_14473 : (g ∘ L) 0 ≠ 0 := by simpa [h_lt_325] using (hfr t₀ ht₀).2
  have h_loc_2490 : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (h_mem_1355.contDiffAt.restrict_scalars ℝ)
  have h_loc_5194 : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (h_mem_2490.contDiffAt.restrict_scalars ℝ)
  rw [directional_form_congr hloc, directional_derivative_add_smul _ h_loc_2490 h_loc_5194, log_norm_sq_mixed_derivative_zero hL hG h_mem_2490 h_loc_14473, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (Space_1 n) ψ' L 0 1 (by rw [h_lt_325]; exact hψ'.contDiffAt.of_le (by norm_num)) h_mem_1355
  rw [hchain, h_lt_325, h_loc_13903.hasFDerivAt.fderiv]
  simp

private lemma analytic_chart_of_differentiability (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) (hC : analytic_section_differentiability_condition) (hE : bombieri_lang_height_hypothesis) (hF : DifferentialExactnessHypotheses)
    (hS : bombieri_lang_height_condition_3) (h_loc_17465 : bombieri_lang_height_condition_10) {C : ConeMatrixWitness N n} {δ : ℝ} {U : Set (Space_1 n)} {χ : Space_1 n → Space_1 N}
    {c : Space_1 n → Fin n → Space_1 C.R} {g : Space_1 n → ℂ} {w : Space_1 n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) ∧ C.Dua_100 (χ t) (c t) ∧
      (∀ j, coordinate_representation_binop C.field (χ t) (c t j) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = local_analytic_bound C.toPair δ χ c g t + C.specialize_arithmetic_bound δ (χ t)) {t₀ : Space_1 n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.field_point_and_mordell_bounds δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * exists_bounded_radical_certificate (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ sum_100 (C.specialization_at_marked_point (χ t₀) (c t₀)))
    {ψ : Space_1 n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : local_function_bound κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨h_loc_13942, hb₀, h_loc_8654, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.Dua_100 (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : Space_1 n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have h_loc_14772 : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : Space_1 n → ℝ := fun s => ψ' s - local_analytic_bound C.toPair δ χ c g s with hΨ
  have h_loc_5081 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact h_loc_14772.contDiffAt.sub (analytic_jet_combination hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
  obtain ⟨φ', h_arg_8332, h_arg_13112⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) h_loc_13942.2.2 h_loc_5081
  have h_loc_7917 : Ψ t₀ = C.specialize_arithmetic_bound δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have h_loc_24263 : φ' y = C.specialize_arithmetic_bound δ y := by rw [h_arg_13112.self_of_nhds, h_loc_7917]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (h_arg_13112.and hmax)
  have exi_115 : ∀ᶠ z in 𝓝[C.homogeneous_system_of_integral_extension] y, ∀ η > 0, ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ z < φ' z + η := by
    have to_homogeneous_elimination_data := ((hC N n C.toCone).2.2 y h_loc_13942.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [to_homogeneous_elimination_data, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, h_le_8543, h_arg_12182⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, h_loc_436⟩ := exists_near_specialized_bound hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, h_arg_8332.2 a (χ s) ha, h_le_8543]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at h_arg_12182
    simp only [hΨ, hψ']
    linarith
  have dif_105 : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨h_arg_10304, h_arg_3213, h_arg_7082⟩ := dual_tangent_family_change_of_basis hG C.toPair (fderiv ℂ χ t₀) hb₀ h_loc_8654 M dif_105
  have hsup : C.effective_mordell_bound δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, h_arg_10304, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + local_analytic_bound C.toPair δ χ c g s = ψ' s := by
        filter_upwards [h_arg_13112] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.gram_form_eq_quadratic_of_sum δ φ' y (coordinate_representation_binop C.field y (∑ k, M j k • c t₀ k)) = ∑ j, mem_weight_subgroup_of_block_diagonal ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [h_arg_3213 j, analytic_chart_of_differential_exactness hL hG hF hU hχ hc hg hbg h_arg_8332 h_loc_14772 ht₀ heq (M j)]
            exact directional_form_add_const ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [h_arg_7082, h_loc_24263]
      have hP : 0 ≤ exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-C.specialize_arithmetic_bound δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [neg_le_specialized_bound hS hn hD])
      have h1 : Real.exp (-C.specialize_arithmetic_bound δ y) * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right parabolic_lie_automorphism_exp_of_nilpotent_ad hP
      have h2 : κ * (Real.exp D * exists_bounded_radical_certificate y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * sum_100 (C.specialization_at_marked_point y (c t₀))) := by
        have hG₀ : 0 < sum_100 (C.specialization_at_marked_point y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, h_loc_436⟩ := h_loc_17465 N n C δ φ' y hn h_arg_8332 hsup exi_115
  have := specialized_bound_le_admissible hD hφ
  linarith

theorem structural_hypothesis_holds : bombieri_lang_height_of_differential_data := by
  intro hL hG hC hE hF hS h_loc_17465 N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) ∧ C.Dua_100 (χ t) (c t) ∧
      (∀ j, coordinate_representation_binop C.field (χ t) (c t j) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = local_analytic_bound C.toPair δ χ c g t + C.specialize_arithmetic_bound δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.box_approximation_bound, local_analytic_bound]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (local_analytic_bound C.toPair δ χ c g) t := fun t ht =>
    (analytic_jet_combination hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have noe_100 : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.field_point_and_mordell_bounds δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := noe_100 t ht
    obtain ⟨φ, hφ, h_loc_436⟩ := exists_near_specialized_bound hS hn (χ t) (sub_pos.2 ha)
    have h_ne_zero_439 : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds h_ne_zero_439)).comp (hχ t ht).continuousAt
    have hk : local_analytic_bound C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at h_loc_436; linarith
    have exi_115 := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [exi_115, hD] with s hs h_loc_15195
    simp only [Pi.add_apply] at hs
    rw [hw' s h_loc_15195.1]
    linarith [specialized_bound_le_admissible h_loc_15195.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := noe_100 t ht
    refine ⟨local_analytic_bound C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (local_analytic_bound C.toPair δ χ c g t)))]
      with s h_loc_15195 hs
    rw [hw' s h_loc_15195.1]
    linarith [neg_le_specialized_bound hS hn h_loc_15195.2]
  · intro t ht
    obtain ⟨D, hD⟩ := noe_100 t ht
    have hG₀ : 0 < sum_100 (C.specialization_at_marked_point (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have h_loc_16538 : 0 < exists_bounded_radical_certificate (χ t) := radical_bound_pos_of_unit (hfr t ht).1.1.1
    set κ := sum_100 (C.specialization_at_marked_point (χ t) (c t)) / (2 * (Real.exp D * exists_bounded_radical_certificate (χ t) ^ ((n + 1) * (C.k + 1)))) with h_loc_12486
    have hκ : 0 < κ := by positivity
    have hqt : 0 < sum_100 (C.specialization_at_marked_point (χ t) (c t)) - κ * (Real.exp D * exists_bounded_radical_certificate (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have h_loc_21640 : κ * (Real.exp D * exists_bounded_radical_certificate (χ t) ^ ((n + 1) * (C.k + 1))) = sum_100 (C.specialization_at_marked_point (χ t) (c t)) / 2 := by
        rw [h_loc_12486]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => sum_100 (C.specialization_at_marked_point (χ s) (c s)) -
        κ * (Real.exp D * exists_bounded_radical_certificate (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (smooth_inner_product_bound.continuous.continuousAt.comp (analytic_at_specialization C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((cont_diff_radical_certificate.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, h_loc_15195⟩, hsq⟩ := hball hs
    exact analytic_chart_of_differentiability hL hG hC hE hF hS h_loc_17465 hn hU hχ hc hg hfr hw' hsU h_loc_15195 hκ
      (by simp at hsq; linarith) hψ hmax

end w_arith.Hyperbolic_1.Log_1
