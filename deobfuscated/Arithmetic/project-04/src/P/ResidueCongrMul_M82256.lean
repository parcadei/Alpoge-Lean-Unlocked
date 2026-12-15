import P.Algebraic_M91589

noncomputable section

open Metric Set Topology Filter

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate drop_nonpos_of_zero_direction)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma exists_nearby_eval_ne_zero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (Space_1 n)}
    {w : Space_1 n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma exists_polynomial_norm_bound (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : Space_1 n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + exists_bounded_radical_certificate ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + exists_bounded_radical_certificate ζ := by linarith
  have h_loc_18213 : ∀ i, ‖ζ i‖ ≤ 1 + exists_bounded_radical_certificate ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ exists_bounded_radical_certificate ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + exists_bounded_radical_certificate ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact h_loc_18213 i
    _ = (1 + exists_bounded_radical_certificate ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + exists_bounded_radical_certificate ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma val_100 {R : Subalgebra k K} (φ : TorusCoordinateRealization R) : φ.val 1 = 1 := by
  simp only [TorusCoordinateRealization.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma residue_congr_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : TorusCoordinateRealization R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [TorusCoordinateRealization.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma jacobian_det_mem_and_eval {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    exists_section_derivative_matrix D z ∈ R ∧ ∀ φ : TorusCoordinateRealization R, φ.val (exists_section_derivative_matrix D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = exists_section_derivative_matrix D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : exists_section_derivative_matrix D z ∈ R := e ▸ M.det.2
  simp only [TorusCoordinateRealization.val, hmem, ↓reduceDIte]
  have e' : (⟨exists_section_derivative_matrix D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma torus_coordinates_hausdorff (R : Subalgebra k K) : T2Space (TorusCoordinateRealization R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : TorusCoordinateRealization R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [TorusCoordinateRealization.val, s.2] using this

private lemma continuous_torus_coordinates {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (TorusCoordinateRealization.exi_110 s : TorusCoordinateRealization R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : TorusCoordinateRealization R) (t : K) => φ.val t))

private lemma local_coordinate_section {R : Subalgebra k K} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : derivations_preserve_ring_and_match_fderiv U D) (hz : ∀ i, z i ∈ R) (h_loc_23680 : ∀ i, U.DifferentiablePointGerm (TorusCoordinateRealization.val (z i)))
    {O : Set (Space_1 n)} {σ : Space_1 n → TorusCoordinateRealization R} (hσ : U.evaluation_chart_condition O σ) {ζ : Space_1 n} (hζ : ζ ∈ O) :
    (fderiv ℂ (TorusCoordinateRealization.exi_110 z ∘ σ) ζ).det = (σ ζ).val (exists_section_derivative_matrix D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (TorusCoordinateRealization.val (z i) ∘ σ) ζ := fun i =>
    ((h_loc_23680 i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (TorusCoordinateRealization.exi_110 z ∘ σ) = fun w i => (TorusCoordinateRealization.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (jacobian_det_mem_and_eval fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma differentiable_polynomial_eval_2 (germ_control_of_bounded_norm : meromorphic_differential_condition) {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n}
    (hU : U.radial_contraction_condition) {f : Fin n → X → ℂ} (hf : ∀ i, U.is_differentiable_function (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.is_differentiable_function fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_16034, -⟩ := germ_control_of_bounded_norm n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using exists_mvpolynomial_of_bivariate (MvPolynomial.C a)
  | add p q hp hq =>
    convert (h_loc_16034 _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (h_loc_16034 _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma independent_of_nonvanishing_section (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {R : Subalgebra k K} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : ClopenCoordinateChart U ξ D) (hz : ∀ i, z i ∈ R)
    (eva_108 : ∀ φ : TorusCoordinateRealization R, φ.val (exists_section_derivative_matrix D z) ≠ 0) : U.Indep (fun i => TorusCoordinateRealization.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨h_loc_16687, hconn⟩ := hU.matrix_bound_of_analytic_bound
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have h_loc_20836 := h_loc_16687.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : Space_1 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ h_loc_20836
  obtain ⟨-, -, h_arg_5107, -⟩ := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n (TorusCoordinateRealization R) U h_loc_16687
  obtain ⟨σ, hσ, hbij⟩ := h_arg_5107 (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.exists_nearby_value_with_bounded_finset (U.p x₀) from ⟨hx₀, rfl⟩)
  have h_loc_23680 : ∀ j, U.DifferentiablePointGerm (TorusCoordinateRealization.val (z j)) := fun j => (hU.germ_control_of_bounded_norm _ (hz j)).1
  have h_loc_6401 : AnalyticAt ℂ (TorusCoordinateRealization.exi_110 z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (TorusCoordinateRealization.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((exists_bihomogeneous_coordinates.bound_index.analytic_ball_subalgebra n _ isOpen_ball).1 _ (h_loc_23680 j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have h_loc_2247 : (fderiv ℂ (TorusCoordinateRealization.exi_110 z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [local_coordinate_section hU.finite_parameter_condition_1 hz h_loc_23680 (hσ i) (mem_ball_self hr)]
    exact eva_108 _
  let e := (LinearMap.equivOfDetNeZero _ h_loc_2247).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (TorusCoordinateRealization.exi_110 z ∘ σ i) (e : Space_1 n →L[ℂ] Space_1 n) (U.p x₀) :=
    h_loc_6401.hasStrictFDerivAt
  have hmem : (TorusCoordinateRealization.exi_110 z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((TorusCoordinateRealization.exi_110 z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := exists_nearby_eval_ne_zero hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma polynomial_nonvanishing_on_chart {X : Type} [TopologicalSpace X] {V : BoundaryClosedFlags X n} (hV : V.radial_contraction_condition) {q : X → Space_1 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (h_le_2500 : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : BoundaryClosedFlags X n).radial_contraction_condition := by
  obtain ⟨hΔ, h_mem_2487, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (h_mem_2487 x hx) (by rw [hq x hx]; exact h_le_2500 x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → Space_1 n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have h_loc_11991 : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at h_loc_11991
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul h_loc_11991)
  · rintro x ⟨hx, h_loc_19762⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact h_loc_19762⟩

private lemma admissible_mul_discriminant {X : Type} [TopologicalSpace X] {V : BoundaryClosedFlags X n} (hΔ : V.Δ ≠ 0) {q : X → Space_1 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.is_differentiable_function f) :
    (⟨V.Ω, q, V.Δ * H⟩ : BoundaryClosedFlags X n).is_differentiable_function f := by
  obtain ⟨h_loc_23680, a, C, hC⟩ := hf
  obtain ⟨C', h_loc_24617, hC'⟩ := exists_polynomial_norm_bound H
  refine ⟨fun O σ hσ => h_loc_23680 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + exists_bounded_radical_certificate (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + exists_bounded_radical_certificate (q x) := by
      have : 0 ≤ exists_bounded_radical_certificate (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + exists_bounded_radical_certificate (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + exists_bounded_radical_certificate (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + exists_bounded_radical_certificate (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + exists_bounded_radical_certificate (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + exists_bounded_radical_certificate (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma invariant_period_family (local_trivialization_of_constant_fibers : extend_family_off_zero_locus) {X : Type} [TopologicalSpace X] [T2Space X] {V : BoundaryClosedFlags X n}
    (hV : V.radial_contraction_condition) {q : X → Space_1 n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, h_loc_20222, -⟩ := local_trivialization_of_constant_fibers n X V hV
  have hopen : IsOpen {ζ : Space_1 n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_loc_20222 (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have h_loc_16063 : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have h_subset_91 : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, polynomial_descent_of_dehomogenization⟩
    have h_mem_1530 : q y ∈ ball (q x) ε := ball_subset_ball hr.le polynomial_descent_of_dehomogenization
    have hlo_133 : y ∈ V.exists_nearby_value_with_bounded_finset (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) h_mem_1530).surjOn hlo_133
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall polynomial_descent_of_dehomogenization, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have nonvanishing_on_closed_ball_of_frequently : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at nonvanishing_on_closed_ball_of_frequently
  exact h_loc_16063 (hC.isClosed.closure_subset_iff.2 h_subset_91 nonvanishing_on_closed_ball_of_frequently)

theorem polynomial_growth_condition_holds : auxiliary_polynomial_data_of_theta_transfer := by
  intro exists_bihomogeneous_coordinates _ k K _ _ _ _ n R U ξ z D hU hz h_loc_2086 hinv
  have h_mem_494 : ∀ i j, D j (z i) ∈ R := fun i j => (hU.finite_parameter_condition_1 (z i) (hz i) j).1
  obtain ⟨h_lt_840, -⟩ := jacobian_det_mem_and_eval h_mem_494
  have eva_108 : ∀ φ : TorusCoordinateRealization R, φ.val (exists_section_derivative_matrix D z) ≠ 0 := by
    intro φ h
    have := residue_congr_mul h_lt_840 hinv φ
    rw [mul_inv_cancel₀ h_loc_2086, val_100, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => TorusCoordinateRealization.val (z i)) 1 := independent_of_nonvanishing_section exists_bihomogeneous_coordinates hU hz eva_108
  refine ⟨hind, fun H hH => ?_⟩
  have h_loc_16175 : ∀ i, U.is_differentiable_function (TorusCoordinateRealization.val (z i)) := fun i => hU.germ_control_of_bounded_norm _ (hz i)
  have h_loc_15576 : U.is_differentiable_function fun φ : TorusCoordinateRealization R => MvPolynomial.eval (φ.exi_110 z) H :=
    differentiable_polynomial_eval_2 exists_bihomogeneous_coordinates.germ_control_of_bounded_norm hU.matrix_bound_of_analytic_bound.1 h_loc_16175 H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.exi_110 z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have bounded_field_representation_one : U.is_differentiable_function (1 : TorusCoordinateRealization R → ℂ) := by
    have := hU.germ_control_of_bounded_norm 1 R.one_mem
    convert this using 1
    funext φ
    exact (val_100 φ).symm
  obtain ⟨-, twisted_real_part_cosine_bound⟩ := exists_bihomogeneous_coordinates.finite_index_condition_30 n (TorusCoordinateRealization R) U (fun φ => MvPolynomial.eval (φ.exi_110 z) H) hU.matrix_bound_of_analytic_bound h_loc_15576 hgne
  obtain ⟨V, J, h_mem_788, hV⟩ := twisted_real_part_cosine_bound (fun i => TorusCoordinateRealization.val (z i)) 1 h_loc_16175 bounded_field_representation_one hind
  have h_loc_13578 : ∀ x ∈ V.Ω, V.p x = x.exi_110 z := fun x hx => funext fun i => by
    simpa [TorusCoordinateRealization.exi_110] using (hV x hx).2.2 i
  obtain ⟨hVs, h_ne_zero_681, ⟨h, h_loc_3725, h_subset_104, h_loc_18213⟩, h_loc_4010, -, -, -⟩ := h_mem_788
  have analytic_polynomial_condition_94 : ∀ x ∈ V.Ω, MvPolynomial.eval (x.exi_110 z) H ≠ 0 := fun x hx => (hV x hx).1
  have := torus_coordinates_hausdorff R
  refine ⟨⟨V.Ω, TorusCoordinateRealization.exi_110 z, V.Δ * H⟩, TorusCoordinateRealization.val (exists_section_derivative_matrix D z), ⟨polynomial_nonvanishing_on_chart hVs h_loc_13578 hH analytic_polynomial_condition_94, h_ne_zero_681,
    ⟨h, h_loc_3725, h_subset_104, fun i => ?_⟩, fun f hf => admissible_mul_discriminant hVs.1 h_loc_13578 hH (h_loc_4010 f hf),
    admissible_mul_discriminant hVs.1 h_loc_13578 hH (h_loc_4010 _ (hU.germ_control_of_bounded_norm _ h_lt_840)), fun x _ => eva_108 x,
    fun O σ hσ ζ hζ _ => local_coordinate_section hU.finite_parameter_condition_1 hz (fun i => (h_loc_16175 i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := h_loc_18213 i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.exi_110 z i * h x = f x
    rw [← h_loc_13578 x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [h_subset_104] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← h_loc_13578 x hx]; exact hVs.2.1 x hx) (analytic_polynomial_condition_94 x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have h_loc_17519 : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := h_ne_zero_681
        have hy' := hy
        rw [h_subset_104] at hy'
        have := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n (TorusCoordinateRealization R) U hU.matrix_bound_of_analytic_bound.1).2.2.2.2.2.2.1 hU.matrix_bound_of_analytic_bound.2.isPreconnected h h_loc_3725.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [h_subset_104]
      exact invariant_period_family exists_bihomogeneous_coordinates.analytic_family_specialization_1 hVs (continuous_torus_coordinates z) h_loc_13578 h_loc_17519 (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
