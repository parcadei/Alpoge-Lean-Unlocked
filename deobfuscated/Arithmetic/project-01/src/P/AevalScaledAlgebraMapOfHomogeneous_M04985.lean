module
public import P.ThetaCoordinatePair_M33885
public import P.UniformModelCondition_M38986
public import P.MatrixFunctionBoundHolds_M63911
public import P.MemThetaIdealIff_M84338

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private lemma mem_period_relation_ideal_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => the_102 M τ z c) P = 0 := by
  rw [period_relation_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => the_102 M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => the_102 M τ z c) P) z = eval₂ i (fun c => the_102 M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma exists_homogenization_eval {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma apply_eq_sum_single_1 {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma eq_zero_of_eval_zero_on_open {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (eva_108 : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := eva_108
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma continuous_period_frame_value {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (I : Option (Fin g) → Der_100 g M) : Continuous fun z => period_frame_value M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ :=
    fun c => matrix_function_bound_holds g M τ hτ c
  unfold period_frame_value
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma theta_ratio_polynomial_vanishing {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (I : Option (Fin g) → Der_100 g M) (hW : ∃ z, period_frame_value M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, the_102 M τ z (I none) ≠ 0 →
      eval (fun j => the_102 M τ z (I (some j)) / the_102 M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ :=
    fun c => matrix_function_bound_holds g M τ hτ c
  have hcont : ∀ c, Continuous fun z => the_102 M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, h_loc_8439⟩ := hW
  have hopen : IsOpen {z | period_frame_value M τ z I ≠ 0} :=
    isOpen_ne_fun (continuous_period_frame_value hτ I) continuous_const
  obtain ⟨map_zeta_ratio_inv_action, polynomial_condition_6, hei_103⟩ :
      ∃ map_zeta_ratio_inv_action, period_frame_value M τ map_zeta_ratio_inv_action I ≠ 0 ∧ the_102 M τ map_zeta_ratio_inv_action (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have exi_115 : (fun z => the_102 M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds h_loc_8439] with z hz using hcon z hz
    apply h_loc_8439
    unfold period_frame_value
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using exi_115.eq_of_nhds
    | some k => simp [exi_115.fderiv_eq]
  set measure_parameter : (Fin g → ℂ) → ℂ := fun z => the_102 M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    the_102 M τ z (I (some j)) / the_102 M τ z (I none) with hR
  have h_analytic_28 : AnalyticAt ℂ R map_zeta_ratio_inv_action :=
    AnalyticAt.pi fun j => ((hA _) map_zeta_ratio_inv_action (Set.mem_univ _)).div ((hA _) map_zeta_ratio_inv_action (Set.mem_univ _)) hei_103
  set D := fderiv ℂ R map_zeta_ratio_inv_action with hD
  have h_loc_13445 : HasFDerivAt R D map_zeta_ratio_inv_action := h_analytic_28.differentiableAt.hasFDerivAt
  have h_inj_54 : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v wed_100
    by_contra h_ne_zero_1148
    have height_bihomogeneous_le : ∀ j : Fin g, measure_parameter map_zeta_ratio_inv_action * fderiv ℂ (fun w => the_102 M τ w (I (some j))) map_zeta_ratio_inv_action v =
        the_102 M τ map_zeta_ratio_inv_action (I (some j)) * fderiv ℂ measure_parameter map_zeta_ratio_inv_action v := by
      intro j
      have h_loc_9674 : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) map_zeta_ratio_inv_action :=
        hasFDerivAt_pi'.1 h_loc_13445 j
      have h0d : HasFDerivAt measure_parameter (fderiv ℂ measure_parameter map_zeta_ratio_inv_action) map_zeta_ratio_inv_action :=
        ((hA _) map_zeta_ratio_inv_action (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have height_bound_prod : HasFDerivAt (fun w => R w j * measure_parameter w)
          (R map_zeta_ratio_inv_action j • fderiv ℂ measure_parameter map_zeta_ratio_inv_action + measure_parameter map_zeta_ratio_inv_action • (ContinuousLinearMap.proj j).comp D) map_zeta_ratio_inv_action :=
        h_loc_9674.mul h0d
      have heq : (fun w => R w j * measure_parameter w) =ᶠ[nhds map_zeta_ratio_inv_action]
          fun w => the_102 M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds hei_103]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, height_bound_prod.fderiv]
      have h_loc_9170 : (D v) j = 0 := by rw [wed_100]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h_loc_9170, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply polynomial_condition_6
    unfold period_frame_value
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ measure_parameter map_zeta_ratio_inv_action v)) fun k => measure_parameter map_zeta_ratio_inv_action * v k, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_1148
      funext k
      have := congr_fun h0 (some k)
      simpa [hei_103, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => the_102 M τ w (I s)) map_zeta_ratio_inv_action (Pi.single k 1) *
          (measure_parameter map_zeta_ratio_inv_action * v k) = measure_parameter map_zeta_ratio_inv_action * fderiv ℂ (fun w => the_102 M τ w (I s)) map_zeta_ratio_inv_action v := by
        rw [apply_eq_sum_single_1 _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [height_bihomogeneous_le j]; ring
  have h_surj_32 : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp h_inj_54
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h_inj_54)
    (LinearMap.range_eq_top.mpr h_surj_32)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) map_zeta_ratio_inv_action := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact h_analytic_28.hasStrictFDerivAt
  have hV : {z | measure_parameter z ≠ 0} ∈ nhds map_zeta_ratio_inv_action :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds hei_103
  have h_loc_2541 : R '' {z | measure_parameter z ≠ 0} ∈ nhds (R map_zeta_ratio_inv_action) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, h_loc_11555, hUo, h_arg_2⟩ := mem_nhds_iff.mp h_loc_2541
  refine eq_zero_of_eval_zero_on_open p U hUo ⟨_, h_arg_2⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := h_loc_11555 hw
  exact hp z hz

private def map_coefficients {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma coeff_map_zero_preserving {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (map_coefficients φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold map_coefficients
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma map_coefficients_add_1 {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    map_coefficients φ (p + q) = map_coefficients φ p + map_coefficients φ q := by
  ext n
  simp [coeff_map_zero_preserving]

private lemma map_coefficients_monomial {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    map_coefficients φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [coeff_map_zero_preserving, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma map_coefficients_mul_scalar_extension {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    map_coefficients φ (h * MvPolynomial.map i q) = map_coefficients φ h * q := by
  classical
  ext n
  rw [coeff_map_zero_preserving, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, coeff_map_zero_preserving]

private lemma map_coefficients_rename {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : map_coefficients φ (rename f p) = rename f (map_coefficients φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, map_coefficients_monomial, map_coefficients_monomial, rename_monomial]
  | add p q hp hq => rw [map_add, map_coefficients_add_1, map_coefficients_add_1, hp, hq, map_add]

private lemma exists_nonzero_renamed_relation_over_base {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with h_loc_3056
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have dependent_of_height_axioms : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [h_loc_3056, LinearMap.toAddMonoidHom_coe, dependent_of_height_axioms, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, map_coefficients φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [map_coefficients_mul_scalar_extension i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : map_coefficients φ (h * 0) = 0 := by
        ext n
        simp [coeff_map_zero_preserving]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, map_coefficients_add_1]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨map_coefficients φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [coeff_map_zero_preserving, h_loc_3056] using this
  · rw [← map_coefficients_rename]
    simpa using key _ hmem 1

private lemma homogeneous_component_rename_1 {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma aeval_scaled_algebra_map_of_homogeneous {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private lemma dehomogenized_evaluation_formula {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, aeval_scaled_algebra_map_of_homogeneous hH]

private lemma exists_dehomogenized_relation {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (eva_108 : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => eva_108 ?_,
    by rw [dehomogenized_evaluation_formula hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases wed_100 : v none = 0
    · rw [wed_100, zero_mul]
    · have h1 := dehomogenized_evaluation_formula (K := L) hH v wed_100
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero wed_100))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def double_level_coordinate (c : Der_100 g M) : Der_100 g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma theta_value_double_level (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Der_100 g M) :
    the_102 (2 * M) τ z (double_level_coordinate c) = the_102 M τ z c := by
  unfold the_102 double_level_coordinate
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma period_frame_evaluation_compatibility {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hcone : period_evaluation_compatible L i τ M F ρ)
    (I : Option (Fin g) → Der_100 g M) (hW : ∃ z, period_frame_value M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ period_relation_ideal L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [mem_period_relation_ideal_iff] at hrel
  have hθ : (fun w => the_102 M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem arithmetic_bound_of_polynomial_hypothesis (h : uniform_model_arithmetic_height_condition) : intermediate_field_polynomial_condition_4 := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone h_loc_24386 hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := period_frame_evaluation_compatibility hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ evaluation_field hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (standard_derivation_conditions hM))) /
        (ρ (X (I none)) / ρ (X (standard_derivation_conditions hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : Der_100 g M → evaluation_field hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → evaluation_field hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have h_loc_15290 : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := exists_homogenization_eval p
    have hrel : rename I H ∈ period_relation_ideal L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [mem_period_relation_ideal_iff] at hrel
    have hpi : p.map i = 0 := by
      refine theta_ratio_polynomial_vanishing hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (evaluation_field hM ρ).val h_loc_15290
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have h_loc_20420 : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := h_loc_20420.map' (f := (evaluation_field hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → Der_100 g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with h_loc_2352
    have blo_104 : J = period_relation_ideal ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [h_loc_2352, twisted_theta_relation_ideal, period_relation_ideal, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → Der_100 g (2 * M) :=
      fun o => double_level_coordinate (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (Der_100 g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have h_linIndep_45 := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at h_linIndep_45
    push Not at h_linIndep_45
    obtain ⟨G, h_loc_10308, hG⟩ := h_linIndep_45
    have wed_100 : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have h_mem_1764 : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← wed_100, h_loc_10308]
    rw [blo_104, mem_period_relation_ideal_iff] at h_mem_1764
    have h_loc_21509 : rename cs G ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M := by
      rw [mem_period_relation_ideal_iff]
      intro z
      have := h_mem_1764 z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, theta_value_double_level] using this
    obtain ⟨G', hG', h_arg_7607⟩ := exists_nonzero_renamed_relation_over_base i cs _ G hG (hgen h_loc_21509)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => szp_100 d
    have h_loc_536 := matrix_field_property g M hg L i τ hτ _ h_arg_7607 d
    rw [homogeneous_component_rename_1, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at h_loc_536
    obtain ⟨p, hp, hp0⟩ := exists_dehomogenized_relation _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 h_loc_536
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have h_loc_24996 : (⇑(evaluation_field hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [h_loc_24996]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have szp_100 : ∀ k : evaluation_field hM ρ, k ∈ algebraicClosure E (evaluation_field hM ρ) := by
    intro k
    have h_loc_18392 : ∀ c, (⟨ρ (X c) / ρ (X (standard_derivation_conditions hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : evaluation_field hM ρ) ∈
          algebraicClosure E (evaluation_field hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (standard_derivation_conditions hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : evaluation_field hM ρ) =
            s c / s (standard_derivation_conditions hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (evaluation_field hM ρ)).restrictScalars L).map
      (evaluation_field hM ρ).val
    have hle : evaluation_field hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, h_loc_18392 c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (szp_100 k)⟩

end w_arith.AbelianHeights_1
