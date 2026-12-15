import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.NormDotProductLe_M89416
import P.HasDerivAtPolynomialEval_M50536
import P.AnalyticBidiscBound_M62382

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory w_arith.Hyperbolic_1.DifferentialIntegration.structural_hypothesis

namespace w_arith.Hyperbolic_1

variable {N n : ℕ}

private def exists_embedding_tensor_retraction (L : ℂ → Fin (n + 1) → Space_1 N) (V : ℂ → Space_1 N) (z : ℂ) : Space_1 (n + 1) :=
  fun a => L z a ⬝ᵥ V z

private theorem analytic_at_tensor_retraction {L : ℂ → Fin (n + 1) → Space_1 N} {V : ℂ → Space_1 N} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z) : AnalyticAt ℂ (exists_embedding_tensor_retraction L V) z := by
  rw [analyticAt_pi_iff]
  intro a
  have h_le_3234 : AnalyticAt ℂ (fun w => L w a) z := analyticAt_pi_iff.1 hL a
  simp only [exists_embedding_tensor_retraction, dotProduct]
  have h := Finset.analyticAt_sum (f := fun i w => L w a i * V w i) Finset.univ
    (fun i _ => (analyticAt_pi_iff.1 h_le_3234 i).mul (analyticAt_pi_iff.1 hV i))
  convert h using 1
  ext w
  simp

private theorem has_deriv_at_dot_product {L : ℂ → Fin (n + 1) → Space_1 N} {V : ℂ → Space_1 N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    HasDerivAt (exists_embedding_tensor_retraction L V) (fun a => deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z) z := by
  rw [hasDerivAt_pi]
  intro a
  have h_le_3234 : HasDerivAt (fun w => L w a) (deriv L z a) z := hasDerivAt_pi.1 hL.hasDerivAt a
  have hV' := hV.hasDerivAt
  simp only [exists_embedding_tensor_retraction, dotProduct]
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun w => L w a i) (deriv L z a i) z := hasDerivAt_pi.1 h_le_3234 i
  have h2 : HasDerivAt (fun w => V w i) (deriv V z i) z := hasDerivAt_pi.1 hV' i
  convert h1.mul h2 using 1

private theorem norm_deriv_tensor_retraction_le {L : ℂ → Fin (n + 1) → Space_1 N} {V : ℂ → Space_1 N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    ‖deriv (exists_embedding_tensor_retraction L V) z‖ ≤ N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by
  rw [(has_deriv_at_dot_product hL hV).deriv]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  calc ‖deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z‖
      ≤ ‖deriv L z a ⬝ᵥ V z‖ + ‖L z a ⬝ᵥ deriv V z‖ := norm_add_le _ _
    _ ≤ N * ‖deriv L z a‖ * ‖V z‖ + N * ‖L z a‖ * ‖deriv V z‖ :=
        add_le_add (DifferentialIntegration.structural_hypothesis.AnalyticContinuity_6.norm_dot_product_le_1 _ _)
          (DifferentialIntegration.structural_hypothesis.AnalyticContinuity_6.norm_dot_product_le_1 _ _)
    _ ≤ N * ‖deriv L z‖ * ‖V z‖ + N * ‖L z‖ * ‖deriv V z‖ := by
        gcongr
        · exact norm_le_pi_norm (deriv L z) a
        · exact norm_le_pi_norm (L z) a
    _ = N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by ring

private theorem analytic_derivative_identity {E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N}
    {X V : ℂ → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N} {s z : ℂ}
    (hX : AnalyticAt ℂ X z) (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z)
    (hE : AnalyticAt ℂ E (X z, L z, s • exists_embedding_tensor_retraction L V z)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, p.1 • exists_embedding_tensor_retraction L V p.2)) (s, z) := by
  have nor_101 : AnalyticAt ℂ (fun p : ℂ × ℂ => exists_embedding_tensor_retraction L V p.2) (s, z) :=
    AnalyticAt.comp (g := exists_embedding_tensor_retraction L V) (f := fun p : ℂ × ℂ => p.2) (analytic_at_tensor_retraction hL hV) analyticAt_snd
  have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (s, z) := hX.comp analyticAt_snd
  have hL2 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (s, z) := hL.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • exists_embedding_tensor_retraction L V p.2)) (s, z) :=
    hX2.prod (hL2.prod (analyticAt_fst.smul nor_101))
  exact AnalyticAt.comp (g := E) (f := fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • exists_embedding_tensor_retraction L V p.2)) hE hg

private theorem tensor_retraction_derivative_identity {E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N}
    {X V : ℂ → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N} {s z : ℂ}
    (hX : DifferentiableAt ℂ X z) (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z)
    (hE : DifferentiableAt ℂ E (X z, L z, s • exists_embedding_tensor_retraction L V z)) :
    ‖deriv (fun w => E (X w, L w, s • exists_embedding_tensor_retraction L V w)) z‖ ≤
      ‖fderiv ℂ E (X z, L z, s • exists_embedding_tensor_retraction L V z)‖ * (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (exists_embedding_tensor_retraction L V) z‖) := by
  have hc := has_deriv_at_dot_product hL hV
  have hg : HasDerivAt (fun w => (X w, L w, s • exists_embedding_tensor_retraction L V w))
      (deriv X z, deriv L z, s • deriv (exists_embedding_tensor_retraction L V) z) z :=
    hX.hasDerivAt.prodMk (hL.hasDerivAt.prodMk (hc.differentiableAt.hasDerivAt.const_smul s))
  have h := hE.hasFDerivAt.comp_hasDerivAt z hg
  rw [show deriv (fun w => E (X w, L w, s • exists_embedding_tensor_retraction L V w)) z = _ from h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  simp only [Prod.norm_def, norm_smul]
  refine max_le ?_ (max_le ?_ ?_)
  · have := norm_nonneg (deriv L z); have := norm_nonneg (deriv (exists_embedding_tensor_retraction L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv (exists_embedding_tensor_retraction L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv L z); linarith


private theorem has_deriv_at_dot_product_1 {k : ℕ} {f g : ℂ → Space_1 k} {f' g' : Space_1 k} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => f w ⬝ᵥ g w) (f' ⬝ᵥ g z + f z ⬝ᵥ g') z := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf' i).mul (hg' i))
  simpa [dotProduct, Finset.sum_add_distrib] using this

private theorem mem_span_of_homogeneous_opposite (C : Cone N n) {y : Space_1 N} {B L : Fin (n + 1) → Space_1 N} {ρ : ℝ}
    {E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N} {V : Space_1 N}
    (hlo_136 : ∀ V, C.HomogeneousOppositeMap y V → V ∈ Submodule.span ℂ (Set.range B))
    (h_loc_16134 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (h_loc_1940 : E (y, L, 0) = y)
    (hE : ∀ v ∈ closedBall (0 : Space_1 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.homogeneous_system_of_integral_extension ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a) (hV : C.HomogeneousOppositeMap y V) :
    deriv (fun s : ℂ => E (y, L, s • fun a => L a ⬝ᵥ V)) 0 = V := by
  have hd : DifferentiableAt ℂ E (y, L, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have h_loc_17868 : HasDerivAt (fun s : ℂ => ((y, L, s • fun a => L a ⬝ᵥ V) :
      Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1)))
      ((0 : Space_1 N), (0 : Fin (n + 1) → Space_1 N), fun a => L a ⬝ᵥ V) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun a => L a ⬝ᵥ V)
  have hd' : HasFDerivAt E (fderiv ℂ E (y, L, 0)) (y, L, (0 : ℂ) • fun a => L a ⬝ᵥ V) := by
    simpa using hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℂ) h_loc_17868
  refine h.deriv.trans ?_
  rw [DifferentialIntegration.structural_hypothesis.AnalyticContinuity_6.opposite_map_span_bound C hlo_136 h_loc_16134 hρ h_loc_1940 hE]
  exact (DifferentialIntegration.structural_hypothesis.AnalyticContinuity_6.eq_sum_smul_of_dual_pairing h_loc_16134 (hlo_136 V hV)).symm

private theorem analytic_tensor_retraction_composition (C : Cone N n) {X V : ℂ → Space_1 N} {L : ℂ → Fin (n + 1) → Space_1 N}
    {B : Fin (n + 1) → Space_1 N} {ρ : ℝ} {E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N}
    (hX : AnalyticAt ℂ X 0) (hL : AnalyticAt ℂ L 0) (hV : AnalyticAt ℂ V 0) (hV0 : V 0 = 0)
    (htan : ∀ᶠ z in 𝓝 0, C.HomogeneousOppositeMap (X z) (V z)) (h_le_3843 : ∀ᶠ z in 𝓝 0, E (X z, L z, 0) = X z)
    (hlo_136 : ∀ V, C.HomogeneousOppositeMap (X 0) V → V ∈ Submodule.span ℂ (Set.range B))
    (h_loc_16134 : ∀ a b, L 0 a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (h_loc_1940 : E (X 0, L 0, 0) = X 0)
    (hE : ∀ v ∈ closedBall (0 : Space_1 (n + 1)) ρ, AnalyticAt ℂ E (X 0, L 0, v) ∧ E (X 0, L 0, v) ∈ C.homogeneous_system_of_integral_extension ∧
      ∀ a, L 0 a ⬝ᵥ (E (X 0, L 0, v) - X 0) = v a) (t : ℂ) :
    deriv (fun z => E (X z, L z, t • exists_embedding_tensor_retraction L V z)) 0 = deriv X 0 + t • deriv V 0 := by
  have hd : DifferentiableAt ℂ E (X 0, L 0, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have hX' := hX.differentiableAt.hasDerivAt
  have hL' := hL.differentiableAt.hasDerivAt
  have hV' := hV.differentiableAt.hasDerivAt
  have hc : HasDerivAt (exists_embedding_tensor_retraction L V) (fun a => L 0 a ⬝ᵥ deriv V 0) 0 := by
    refine hasDerivAt_pi.2 fun a => ?_
    have h := has_deriv_at_dot_product_1 (hasDerivAt_pi.1 hL' a) hV'
    simpa [exists_embedding_tensor_retraction, hV0] using h
  have hc0 : exists_embedding_tensor_retraction L V 0 = 0 := by funext a; simp [exists_embedding_tensor_retraction, hV0]
  have h1 : fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0) = deriv X 0 := by
    have hg : HasDerivAt (fun z => ((X z, L z, (0 : Space_1 (n + 1))) :
        Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1))) (deriv X 0, deriv L 0, 0) 0 :=
      hX'.prodMk (hL'.prodMk (hasDerivAt_const _ _))
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
    have h2 : HasDerivAt X (fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0)) 0 :=
      h.congr_of_eventuallyEq (by filter_upwards [h_le_3843] with z hz; exact hz.symm)
    exact h2.unique hX'
  have h_loc_25210 : C.HomogeneousOppositeMap (X 0) (deriv V 0) := by
    intro j
    have hgr : HasDerivAt (fun z => prime_factors_at_chart (C.eqn j) (X z))
        (fun i => ∑ k, MvPolynomial.eval (X 0) (MvPolynomial.pderiv k (MvPolynomial.pderiv i (C.eqn j))) *
          deriv X 0 k) 0 :=
      hasDerivAt_pi.2 fun i => DifferentialIntegration.structural_hypothesis.PolynomialVariables_2.has_deriv_at_polynomial_eval _ hX'
    have h := has_deriv_at_dot_product_1 hgr hV'
    rw [hV0, dotProduct_zero, zero_add] at h
    have h0 : HasDerivAt (fun z => prime_factors_at_chart (C.eqn j) (X z) ⬝ᵥ V z) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [htan] with z hz; exact hz j)
    exact h.unique h0
  have h3 : fderiv ℂ E (X 0, L 0, 0) (0, 0, fun a => L 0 a ⬝ᵥ deriv V 0) = deriv V 0 := by
    rw [DifferentialIntegration.structural_hypothesis.AnalyticContinuity_6.opposite_map_span_bound C hlo_136 h_loc_16134 hρ h_loc_1940 hE]
    exact (DifferentialIntegration.structural_hypothesis.AnalyticContinuity_6.eq_sum_smul_of_dual_pairing h_loc_16134 (hlo_136 _ h_loc_25210)).symm
  have hg : HasDerivAt (fun z => ((X z, L z, t • exists_embedding_tensor_retraction L V z) :
      Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1)))
      (deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) 0 :=
    hX'.prodMk (hL'.prodMk (hc.const_smul t))
  have hle_121 : HasFDerivAt E (fderiv ℂ E (X 0, L 0, 0)) (X 0, L 0, t • exists_embedding_tensor_retraction L V 0) := by
    rw [hc0, smul_zero]; exact hd.hasFDerivAt
  have h := hle_121.comp_hasDerivAt (0 : ℂ) hg
  refine h.deriv.trans ?_
  have hsplit : ((deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) :
      Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1)) =
      (deriv X 0, deriv L 0, 0) + t • ((0 : Space_1 N), (0 : Fin (n + 1) → Space_1 N),
        fun a => L 0 a ⬝ᵥ deriv V 0) := by
    simp
  rw [hsplit, map_add, map_smul, h1, h3]


private theorem lifted_basis_and_norm_on_ball {C : Cone N n} {T : ℝ} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N}
    {L : ℂ → Fin (n + 1) → Space_1 N} (h : C.analytic_frame_condition T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.IntegralDifferentialBasis (X z) (Fin.cons (X z) (B z)) ∧ ‖X z‖ ≤ max T (N * T) ∧ 1 ≤ max T (N * T) * ‖X z‖ ∧
      ‖(Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N)‖ ≤ max T (N * T) ∧ ‖L z‖ ≤ max T (N * T) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N) b = if a = b then 1 else 0 := by
  obtain ⟨hfr, hX, hB, hL⟩ := h
  obtain ⟨hfz, h_lt_573⟩ := hfr z hz
  have h_loc_21766 := hX.2.1 z hz
  have h_mem_1702 := hB.2.1 z hz
  have h_loc_23182 := hL.2.1 z hz
  have hT : 0 ≤ T := (norm_nonneg _).trans h_loc_21766
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using h_lt_573 0 0
  have h2 : (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := by
    have := AnalyticContinuity_6.norm_dot_product_le_1 (L z 0) (X z)
    rwa [h1, norm_one] at this
  have h3 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans h_loc_23182
  refine ⟨hfz, h_loc_21766.trans (le_max_left _ _), ?_, ?_, h_loc_23182.trans (le_max_left _ _), h_lt_573⟩
  · calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h2
      _ ≤ N * T * ‖X z‖ := by gcongr
      _ ≤ max T (N * T) * ‖X z‖ := by gcongr; exact le_max_right _ _
  · refine (pi_norm_le_iff_of_nonneg (hT.trans (le_max_left _ _))).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h_loc_21766.trans (le_max_left _ _)
    · simpa using ((norm_le_pi_norm (B z) j).trans h_mem_1702).trans (le_max_left _ _)

private theorem integrable_on_of_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {f : ℂ → E} (hf : analytic_growth_bound T f) : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.1.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem analytic_differential_identity_1 {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] {f : ℂ → E₄} {X : ℂ → E₁} {L : ℂ → E₂} {V : ℂ → E₃}
    {T c : ℝ} (hX : analytic_growth_bound T X) (hL : analytic_growth_bound T L) (hV : analytic_growth_bound T V)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ c ^ 2 * (9 * T) := by
  have iX := integrable_on_of_analytic hX
  have iL := integrable_on_of_analytic hL
  have tuple_closure_hom := integrable_on_of_analytic hV
  have h_integrable_77 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := iX.add iL
  have hsum : IntegrableOn (fun z => c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)))
      (ball 0 1) := ((iX.add iL).add tuple_closure_hom).const_mul 3 |>.const_mul (c ^ 2)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hsum ?_
        refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
        have h := hf z hz
        have h0 : 0 ≤ ‖deriv f z‖ := norm_nonneg _
        have hx := norm_nonneg (deriv X z)
        have hl := norm_nonneg (deriv L z)
        have wed_100 := norm_nonneg (deriv V z)
        calc ‖deriv f z‖ ^ 2 ≤ (c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ ≤ _ := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
            nlinarith [sq_nonneg (‖deriv X z‖ - ‖deriv L z‖), sq_nonneg (‖deriv X z‖ - ‖deriv V z‖),
              sq_nonneg (‖deriv L z‖ - ‖deriv V z‖)]
    _ = c ^ 2 * (3 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2)) := by
        rw [integral_const_mul, integral_const_mul]
        congr 2
        rw [integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2)
          (g := fun z => ‖deriv V z‖ ^ 2) h_integrable_77 tuple_closure_hom,
          integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2)
          (g := fun z => ‖deriv L z‖ ^ 2) iX iL]
    _ ≤ c ^ 2 * (9 * T) := by
        have := hX.2.2
        have := hL.2.2
        have := hV.2.2
        have hs : ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
            ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2) * 3 ≤ 9 * T := by linarith
        have := sq_nonneg c
        nlinarith

theorem norm_dot_product_structural_hypothesis_holds : structural_hypothesis := by
  intro hcone h_loc_84 N n C T
  obtain ⟨ρ, hρ, E, hE⟩ := h_loc_84 N n C (max T (N * T))
  obtain ⟨ε, hε, M₀, M₁, h_loc_3537, hM₁, noe_100⟩ := AnalyticContinuity_6.cone_uniform_bound C (E := E)
    fun y B L hB h1 h2 h3 h4 hd v wed_100 => ((hE y B L hB h1 h2 h3 h4 hd).2 v wed_100).1
  have h_loc_17465 : (0 : ℝ) < N * T ^ 2 + 1 := by positivity
  set r : ℝ := ρ / (2 * (N * T ^ 2 + 1)) with h_arg_1849
  have hr : 0 < r := by positivity
  set K : ℝ := M₁ * (1 + r * N * |T|) with h_arg_5142
  have hK : 0 ≤ K := by positivity
  refine ⟨r, hr, 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) + (8 * K / r ^ 3) ^ 2 * (9 * |T|),
    fun X B L V hF h_le_2148 hV0 htan => ?_⟩
  have com_102 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => lifted_basis_and_norm_on_ball hF hz
  have hT : 0 ≤ T := (norm_nonneg _).trans (hF.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have h_le_4924 : |T| = T := abs_of_nonneg hT
  have h_loc_2332 := hF.2.1.1
  have h_le_3234 := hF.2.2.2.1
  have polynomial_degree_condition_holds_11 := h_le_2148.1
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exists_embedding_tensor_retraction L V z‖ ≤ N * T * T := fun z hz =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (AnalyticContinuity_6.norm_dot_product_le_1 (L z a) (V z)).trans (by
        gcongr
        · exact (norm_le_pi_norm (L z) a).trans (hF.2.2.2.2.1 z hz)
        · exact h_le_2148.2.1 z hz)
  have h_loc_18716 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1, ‖s • exists_embedding_tensor_retraction L V z‖ ≤ ρ := by
    intro s hs z hz
    rw [norm_smul]
    have hs' : ‖s‖ ≤ 2 * r := by simpa using hs
    have h_le_4404 : 2 * r * (N * T * T) ≤ ρ := by
      rw [h_arg_1849, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hρ.le, sq_nonneg T]
    calc ‖s‖ * ‖exists_embedding_tensor_retraction L V z‖ ≤ 2 * r * (N * T * T) :=
          mul_le_mul hs' (hcb z hz) (norm_nonneg _) (by positivity)
      _ ≤ ρ := h_le_4404
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ E (X z, L z, s • exists_embedding_tensor_retraction L V z) ∧ ‖E (X z, L z, s • exists_embedding_tensor_retraction L V z)‖ ≤ M₀ ∧
        ‖fderiv ℂ E (X z, L z, s • exists_embedding_tensor_retraction L V z)‖ ≤ M₁ := by
    intro s hs z hz
    obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := com_102 z hz
    exact noe_100 _ _ _ _ h1 h2 h3 h4 h5 abv_100 (h_loc_18716 s hs z hz) _ (by rw [dist_self]; exact hε.le)
  obtain ⟨W, R, h_analytic_53, h_le_6269, hR⟩ := AnalyticJacobian.analytic_bidisc_bound (F := fun s z => E (X z, L z, s • exists_embedding_tensor_retraction L V z)) hr
    (fun s hs z hz => analytic_derivative_identity (h_loc_2332 z hz) (h_le_3234 z hz) (polynomial_degree_condition_holds_11 z hz) (exists_ad_nilpotent_eigenvector_of_row_pairings s hs z hz).1)
    (fun s hs z hz => (exists_ad_nilpotent_eigenvector_of_row_pairings s (closedBall_subset_closedBall (by linarith) hs) z hz).2.1)
  have h_loc_1074 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) =>
    hE _ _ _ (com_102 z hz).1 (com_102 z hz).2.1 (com_102 z hz).2.2.1 (com_102 z hz).2.2.2.1 (com_102 z hz).2.2.2.2.1
      (com_102 z hz).2.2.2.2.2
  have h_mem_196 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ U, C.HomogeneousOppositeMap (X z) U →
      U ∈ Submodule.span ℂ (Set.range (Fin.cons (X z) (B z) : Fin (n + 1) → Space_1 N)) := fun z hz =>
    ((hcone N n C).2.2 (X z) (com_102 z hz).1.1).2.2.1 _ (com_102 z hz).1
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, (0 : ℂ) • exists_embedding_tensor_retraction L V z) = X z := fun z hz => by
    rw [zero_smul]; exact (h_loc_1074 z hz).1
  have dimension_eq : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (fun s : ℂ => E (X z, L z, s • exists_embedding_tensor_retraction L V z)) 0 = V z :=
    fun z hz => mem_span_of_homogeneous_opposite C (h_mem_196 z hz) (com_102 z hz).2.2.2.2.2 hρ (h_loc_1074 z hz).1 (h_loc_1074 z hz).2
      (htan z hz)
  have has_deriv_at_radial_eval : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun w => E (X w, L w, s • exists_embedding_tensor_retraction L V w)) z‖ ≤
        K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
    intro z hz s hs
    have hz' := ball_subset_closedBall hz
    have det_eq_weight_two_minor : s ∈ closedBall (0 : ℂ) (2 * r) := closedBall_subset_closedBall (by linarith) hs
    have hs' : ‖s‖ ≤ r := by simpa using hs
    have h1 := tensor_retraction_derivative_identity (E := E) (s := s) (h_loc_2332 z hz').differentiableAt (h_le_3234 z hz').differentiableAt
      (polynomial_degree_condition_holds_11 z hz').differentiableAt (exists_ad_nilpotent_eigenvector_of_row_pairings s det_eq_weight_two_minor z hz').1.differentiableAt
    have h2 := norm_deriv_tensor_retraction_le (h_le_3234 z hz').differentiableAt (polynomial_degree_condition_holds_11 z hz').differentiableAt
    have h_loc_23182 : ‖L z‖ ≤ T := hF.2.2.2.2.1 z hz'
    have h_le_440 : ‖V z‖ ≤ T := h_le_2148.2.1 z hz'
    have hx := norm_nonneg (deriv X z)
    have hl := norm_nonneg (deriv L z)
    have wed_100 := norm_nonneg (deriv V z)
    have h3 : ‖deriv (exists_embedding_tensor_retraction L V) z‖ ≤ N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      refine h2.trans ?_
      have : ‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖ ≤ T * (‖deriv L z‖ + ‖deriv V z‖) := by nlinarith
      calc (N : ℝ) * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) ≤ N * (T * (‖deriv L z‖ + ‖deriv V z‖)) := by
            gcongr
        _ = _ := by ring
    have h4 : ‖s‖ * ‖deriv (exists_embedding_tensor_retraction L V) z‖ ≤ r * N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      calc ‖s‖ * ‖deriv (exists_embedding_tensor_retraction L V) z‖ ≤ r * (N * T * (‖deriv L z‖ + ‖deriv V z‖)) :=
            mul_le_mul hs' h3 (norm_nonneg _) hr.le
        _ = _ := by ring
    have h_le_3186 : 0 ≤ r * N * T := by positivity
    calc ‖deriv (fun w => E (X w, L w, s • exists_embedding_tensor_retraction L V w)) z‖
        ≤ ‖fderiv ℂ E (X z, L z, s • exists_embedding_tensor_retraction L V z)‖ *
          (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (exists_embedding_tensor_retraction L V) z‖) := h1
      _ ≤ M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖)) := by
          gcongr
          exact (exists_ad_nilpotent_eigenvector_of_row_pairings s det_eq_weight_two_minor z hz').2.2
      _ ≤ K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
          rw [h_arg_5142, h_le_4924]
          calc M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖))
              ≤ M₁ * ((1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hM₁
            _ = M₁ * (1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by ring
  have h_loc_2699 : ∀ c : ℝ, 0 ≤ c → 0 ≤ c ^ 2 * (9 * |T|) := fun c _ => by positivity
  have h_loc_11125 : 0 ≤ 4 * M₀ / r ^ 2 := by positivity
  have h_le_3113 : 0 ≤ 8 * M₀ / r ^ 3 := by positivity
  have h_loc_15306 := h_loc_2699 (4 * K / r ^ 2) (by positivity)
  have h_loc_1308 := h_loc_2699 (8 * K / r ^ 3) (by positivity)
  have hW' : 4 * M₀ / r ^ 2 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  have hR' : 8 * M₀ / r ^ 3 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  refine ⟨fun s z => E (X z, L z, s • exists_embedding_tensor_retraction L V z), fun t ht z hz => ⟨analytic_derivative_identity (h_loc_2332 z hz) (h_le_3234 z hz) (polynomial_degree_condition_holds_11 z hz)
      (exists_ad_nilpotent_eigenvector_of_row_pairings t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz).1, ?_⟩,
    W, R, ⟨h_analytic_53, fun z hz => (h_le_6269 z hz).trans hW', ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := com_102 z hz
    exact ((hE _ _ _ h1 h2 h3 h4 h5 abv_100).2 _ (by
      simpa using h_loc_18716 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz)).2.1
  · have := analytic_differential_identity_1 (f := W) (c := 4 * K / r ^ 2) hF.2.1 hF.2.2.2 h_le_2148 fun z hz => by
      have := (hR 0 (mem_ball_self hr)).2.2 z hz _ (has_deriv_at_radial_eval z hz)
      calc ‖deriv W z‖ ≤ 4 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 2 := this.1
        _ = _ := by ring
    rw [← h_le_4924] at this
    linarith
  obtain ⟨h_loc_13567, h_le_1608, h_loc_13445⟩ := hR t ht
  refine ⟨⟨h_loc_13567, fun z hz => (h_le_1608 z hz).1.trans hR', ?_⟩, fun z hz => ?_, ?_, ?_⟩
  · have := analytic_differential_identity_1 (f := R t) (c := 8 * K / r ^ 3) hF.2.1 hF.2.2.2 h_le_2148 fun z hz => by
      have := h_loc_13445 z hz _ (has_deriv_at_radial_eval z hz)
      calc ‖deriv (R t) z‖ ≤ 8 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 3 := this.2
        _ = _ := by ring
    rw [← h_le_4924] at this
    linarith
  · have := (h_le_1608 z hz).2
    rw [hF0 z hz, dimension_eq z hz] at this
    exact this
  · have h0 : exists_embedding_tensor_retraction L V 0 = 0 := by
      funext a
      simp [exists_embedding_tensor_retraction, hV0]
    simp only [h0, smul_zero]
    exact (h_loc_1074 0 (mem_closedBall_self zero_le_one)).1
  · have h0 := mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1) (x := (0 : ℂ))
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
    exact analytic_tensor_retraction_composition C (h_loc_2332 0 h0) (h_le_3234 0 h0) (polynomial_degree_condition_holds_11 0 h0) hV0
      (Filter.mem_of_superset hnhds fun z hz => htan z hz)
      (Filter.mem_of_superset hnhds fun z hz => (h_loc_1074 z hz).1) (h_mem_196 0 h0) (com_102 0 h0).2.2.2.2.2 hρ
      (h_loc_1074 0 h0).1 (h_loc_1074 0 h0).2 t

end w_arith.Hyperbolic_1
