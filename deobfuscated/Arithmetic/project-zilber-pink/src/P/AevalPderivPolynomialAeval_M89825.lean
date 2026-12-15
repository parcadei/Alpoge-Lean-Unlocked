import P.WittCoordinateLift_M56061
import P.LiftUniqueOfJacobian_M76406

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.polynomial_ideal_degree_condition
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : BoundedProjectionData s → L → ℂ} {p : BoundedProjectionData s} {q : K} {n : ℕ}

lemma kaehler_derivative_aeval {σ : Type} [Fintype σ] {u : BoundedProjectionData s → σ → ℂ} {u' : σ → BoundedProjectionData s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma analytic_at_eval_two_witt_period (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma aeval_mem_bounded_product_ring {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ BoundedProductRing L) (G : MvPolynomial σ ℚ) : aeval u G ∈ BoundedProductRing L := by
  have := is_admissible_matrix.galois_equivariant_correspondence_growth.polynomial_intertwine_of_linear (BoundedProductRing L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev elliptic_quotient_parameter (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def PairedRepresentationBounds : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ WittCoordinateLift (β z) ∧ ∀ q ∈ iterated_ratio_closure δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : RationalBoxApproximation δ L₀ w) (hL : iterated_ratio_closure δ L₀ (n + 1) ⊆ L)
include S hL
lemma RationalBoxApproximation.aev_100 (ana_103 : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, WittCoordinateLift (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ iterated_ratio_closure δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have homogeneous_relation_matrix : ∀ o : Option (Fin s), o.elim q w ∈ iterated_ratio_closure δ L₀ n := Option.rec m (S.mem' n)
  have bifiltration_and_deriv_compatibility_of_over := fun o => mem_generated_algebra_iff_aeval (hL (.inl (homogeneous_relation_matrix o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, WittCoordinateLift y → ev y 0 = 0 := fun y t => by simpa using t.cont_diff_and_polynomial_of_linear_generators 0
  have d := (kaehler_derivative_aeval (fun o : Option _ => (analytic_at_eval_two_witt_period ana_103 (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp bifiltration_and_deriv_compatibility_of_over Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : BoundedProjectionData s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (is_admissible_matrix.K.derivation_aeval_eq_sum_pderiv_mul_3 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.dot_singleton_coordinate (fun _ => aeval_mem_bounded_product_ring bifiltration_and_deriv_compatibility_of_over _) fun o => mem_generated_algebra_iff_aeval (hL (S.differential_pair_mem (homogeneous_relation_matrix o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.cont_diff_and_polynomial_of_linear_generators 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp bifiltration_and_deriv_compatibility_of_over] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma RationalBoxApproximation.tendsto_derivative_eval (G : PairedRepresentationBounds δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ iterated_ratio_closure δ L₀ j) (x0 : transform_bivariate δ x ≠ 0) (hq : q ∈ iterated_ratio_closure δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → iterated_directional_deriv (fun z b a => ev (β z) (deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (exists_uniform_valuation_bound_of_is_algebraic δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (iterate_mem_ratio_closure hx hq l)
    filter_upwards [(RationalBoxApproximation.tendsto_derivative_eval G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : BoundedProjectionData s →L[ℂ] ℂ => T fun a => ev (β z) (deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a))) c).trans ?_
    rw [exists_uniform_valuation_bound_of_is_algebraic, S.pos_def_sum_congruences x0, d.2.1.dot_singleton_coordinate (fun a => mem_generated_algebra_iff_aeval (hL (pderiv_mem (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => mem_generated_algebra_iff_aeval (hL (S.differential_pair_mem m a)), pi_eq_sum_univ' fun a => ev (β z) (deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma RationalBoxApproximation.bound (G : PairedRepresentationBounds δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (adjoint_relation_of_local_coordinates : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, elliptic_quotient_parameter (β p) q ≤ 1 → projection_growth_bound A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (elliptic_quotient_parameter (β p)) 0 x₀) (t' : Top δ L₀ (elliptic_quotient_parameter (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (elliptic_quotient_parameter (β p)) (k * i) x → T ^ k * elliptic_quotient_parameter (β p) (transform_bivariate δ x₀) ^ (3 ^ i * e) ≤
      (C * elliptic_quotient_parameter (β p) (transform_bivariate δ x') ^ m) ^ k * elliptic_quotient_parameter (β p) (transform_bivariate δ x) ^ (3 ^ i * e) := by
  obtain ⟨ana_103, pt, -⟩ := G.self_of_nhds
  have V := pt.eigenvalue_valuation_eq_of_integral_left_mul (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ iterated_ratio_closure δ L₀ (j + 1), a ∈ BoundedProductRing L := fun j h a c => mem_generated_algebra_iff_aeval (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.localized_indicator_weight_sub_eq V t
    have x0 : transform_bivariate δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have homogeneous_relation_matrix := fun a => (t.1 a).1
    have o : 1 ≤ elliptic_quotient_parameter (β p) (transform_bivariate δ x₂) / elliptic_quotient_parameter (β p) (transform_bivariate δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (homogeneous_relation_matrix a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => analytic_at_eval_two_witt_period ana_103 _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq bracket_quadratic_form_le l hl => by
        rw [(S.tendsto_derivative_eval hL G homogeneous_relation_matrix x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.exists_glued_residue_data V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) bracket_quadratic_form_le l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a))).det := pt.det (M := of fun b a => deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a)) fun b a => r _ hk' _ (pderiv_mem homogeneous_relation_matrix (S.mem' _ a) b)
    rw [S.derivative_matrix_eq_inverse x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (deriv_eval_eq_sum_linear_coeff_mul_deriv δ x b (w a))).det‖ = (elliptic_quotient_parameter (β p) (transform_bivariate δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.exi_104 (r _ hk' _ (S.derivation_of_witt_relations homogeneous_relation_matrix)) (r _ hk' _ (S.inv' _ _ (S.derivation_of_witt_relations homogeneous_relation_matrix))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (homogeneous_relation_matrix a), (t.1 a).2⟩) m
    have n1 := V.nn (transform_bivariate δ x')
    have power_growth_estimate_of_le_pow := V.nn (transform_bivariate δ x₂)
    calc _ = T * (T ^ k * elliptic_quotient_parameter (β p) (transform_bivariate δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) adjoint_relation_of_local_coordinates
      _ = (C * elliptic_quotient_parameter (β p) (transform_bivariate δ x') ^ m) ^ k * (T * elliptic_quotient_parameter (β p) (transform_bivariate δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (elliptic_quotient_parameter (β p) (transform_bivariate δ x') ^ m * C * elliptic_quotient_parameter (β p) (transform_bivariate δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end finite_scale_index.Z.polynomial_ideal_degree_condition
