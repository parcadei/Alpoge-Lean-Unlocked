import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.Hyperbolic_1

variable {N n : ℕ}

private lemma fderiv_polynomial_eval_1 (G : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    HasFDerivAt (fun p : Space_1 N => MvPolynomial.eval p G)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i G) • ContinuousLinearMap.proj i : Space_1 N →L[ℂ] ℂ) y := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const (MvPolynomial.eval y (MvPolynomial.C a)) y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext x; simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hasFDerivAt_apply i y) using 1
    · ext x; simp
    · ext v
      simp [MvPolynomial.pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring_nf

private lemma analytic_at_mv_polynomial_eval_1 (G : MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    AnalyticAt ℂ (fun p : Space_1 N => MvPolynomial.eval p G) y := by
  exact AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space_1 N)) G y trivial

private lemma cone_local_equations (C : Cone N n) {y : Space_1 N} {μ : Fin C.order_2 → Fin C.count}
    {h : MvPolynomial (Fin N) ℂ} (hy : y ∈ C.homogeneous_system_of_integral_extension) (hh : MvPolynomial.eval y h ≠ 0)
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {V : Space_1 N}
    (hV : ∀ a, prime_factors_at_chart (C.eqn (μ a)) y ⬝ᵥ V = 0) : C.HomogeneousOppositeMap y V := by
  intro j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have key : MvPolynomial.eval y h • prime_factors_at_chart (C.eqn j) y = ∑ a, MvPolynomial.eval y (c a) • prime_factors_at_chart (C.eqn (μ a)) y := by
    ext i
    have := congrArg (fun P => MvPolynomial.eval y (MvPolynomial.pderiv i P)) hc
    simp [hy.2] at this
    simp [prime_factors_at_chart, this]
  have h2 := congrArg (· ⬝ᵥ V) key
  simp only [smul_dotProduct, smul_eq_mul] at h2
  rw [sum_dotProduct] at h2
  simp [smul_dotProduct, hV] at h2
  tauto

private lemma cone_vanishing_of_selected (C : Cone N n) {μ : Fin C.order_2 → Fin C.count} {h : MvPolynomial (Fin N) ℂ}
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {p : Space_1 N} (hp : p ≠ 0)
    (hh : MvPolynomial.eval p h ≠ 0) (hz : ∀ a, MvPolynomial.eval p (C.eqn (μ a)) = 0) : p ∈ C.homogeneous_system_of_integral_extension := by
  refine ⟨hp, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have := congrArg (MvPolynomial.eval p) hc
  simp [hz] at this
  tauto

private lemma exists_analytic_cone_neighborhoods (hC : analytic_section_differentiability_condition) (C : Cone N n) {y : Space_1 N} {B L : Fin (n + 1) → Space_1 N}
    (hB : C.IntegralDifferentialBasis y B) (hL : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) :
    ∃ (S : Set (Space_1 N × (Fin (n + 1) → Space_1 N))) (W : Set (Space_1 (n + 1) × (Fin (n + 1) → Space_1 N)))
      (g : Space_1 (n + 1) × (Fin (n + 1) → Space_1 N) → Space_1 N),
      IsOpen S ∧ (y, L) ∈ S ∧ IsOpen W ∧ ((fun a => L a ⬝ᵥ y), L) ∈ W ∧
      (∀ p q L', p ∈ C.homogeneous_system_of_integral_extension → q ∈ C.homogeneous_system_of_integral_extension → (p, L') ∈ S → (q, L') ∈ S →
        (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.homogeneous_system_of_integral_extension ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
  classical
  obtain ⟨hy, hBt, hBi⟩ := hB
  obtain ⟨μ, -, h, hh, hμ⟩ := C.smooth y hy.1 hy.2
  let f : Space_1 N × (Fin (n + 1) → Space_1 N) → (Fin C.order_2 → ℂ) × Space_1 (n + 1) × (Fin (n + 1) → Space_1 N) :=
    fun x => (fun a => MvPolynomial.eval x.1 (C.eqn (μ a)), fun a => x.2 a ⬝ᵥ x.1, x.2)
  let block_projection_1 := ContinuousLinearMap.fst ℂ (Space_1 N) (Fin (n + 1) → Space_1 N)
  let project_tail_blocks := ContinuousLinearMap.snd ℂ (Space_1 N) (Fin (n + 1) → Space_1 N)
  let scalar_tower_polynomial_comparison : Fin (n + 1) → Fin N → (Space_1 N × (Fin (n + 1) → Space_1 N)) →L[ℂ] ℂ :=
    fun a i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj a).comp project_tail_blocks)
  let pt : Fin N → (Space_1 N × (Fin (n + 1) → Space_1 N)) →L[ℂ] ℂ := fun i => (ContinuousLinearMap.proj i).comp block_projection_1
  have period_pairing_add_left_1 : ∀ x, AnalyticAt ℂ f x := by
    intro x
    refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ analyticAt_snd)
    · exact analyticAt_pi_iff.2 fun a => (analytic_at_mv_polynomial_eval_1 _ _).comp analyticAt_fst
    · refine analyticAt_pi_iff.2 fun a => ?_
      have : (fun x : Space_1 N × (Fin (n + 1) → Space_1 N) => x.2 a ⬝ᵥ x.1) = ∑ i, fun x => scalar_tower_polynomial_comparison a i x * pt i x := by
        ext x; simp [dotProduct, scalar_tower_polynomial_comparison, pt, block_projection_1, project_tail_blocks]
      rw [this]
      exact Finset.analyticAt_sum _ fun i _ => ((scalar_tower_polynomial_comparison a i).analyticAt x).mul ((pt i).analyticAt x)
  let h_loc_2829 : Fin C.order_2 → Space_1 N →L[ℂ] ℂ :=
    fun a => ∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ a))) • ContinuousLinearMap.proj i
  let D : (Space_1 N × (Fin (n + 1) → Space_1 N)) →L[ℂ] (Fin C.order_2 → ℂ) × Space_1 (n + 1) × (Fin (n + 1) → Space_1 N) :=
    (ContinuousLinearMap.pi fun a => (h_loc_2829 a).comp block_projection_1).prod
      ((ContinuousLinearMap.pi fun a => ∑ i, (L a i • pt i + y i • scalar_tower_polynomial_comparison a i)).prod project_tail_blocks)
  have hD : HasFDerivAt f D (y, L) := by
    refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ project_tail_blocks.hasFDerivAt)
    · exact hasFDerivAt_pi.2 fun a => (fderiv_polynomial_eval_1 _ _).comp (y, L) hasFDerivAt_fst
    · refine hasFDerivAt_pi.2 fun a => ?_
      have : (fun x : Space_1 N × (Fin (n + 1) → Space_1 N) => x.2 a ⬝ᵥ x.1) = fun x => ∑ i, scalar_tower_polynomial_comparison a i x * pt i x := by
        ext x; simp [dotProduct, scalar_tower_polynomial_comparison, pt, block_projection_1, project_tail_blocks]
      rw [this]
      exact HasFDerivAt.fun_sum fun i _ => ((scalar_tower_polynomial_comparison a i).hasFDerivAt.mul (pt i).hasFDerivAt).congr_fderiv (by
        ext u <;> simp [scalar_tower_polynomial_comparison, pt, block_projection_1, project_tail_blocks, add_comm])
  have hinj : Function.Injective D := by
    intro u v huv
    have h0 : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h3 : (u - v).2 = 0 := congrArg (fun z => z.2.2) h0
    have h2 : ∀ a, L a ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.2.1) h0) a
      simpa [D, scalar_tower_polynomial_comparison, pt, block_projection_1, project_tail_blocks, h3, dotProduct] using this
    have h1 : ∀ a, prime_factors_at_chart (C.eqn (μ a)) y ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.1) h0) a
      simpa [D, h_loc_2829, block_projection_1, prime_factors_at_chart, dotProduct] using this
    have hlo_136 := ((hC N n C).2.2 y hy).2.2.1 B ⟨hy, hBt, hBi⟩ _ (cone_local_equations C hy hh hμ h1)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hlo_136
    have hc0 : ∀ a, c a = 0 := by
      intro a
      have := h2 a
      rw [← hc, dotProduct_sum] at this
      simpa [dotProduct_smul, hL] using this
    have h4 : (u - v).1 = 0 := by rw [← hc]; simp [hc0]
    exact sub_eq_zero.1 (Prod.ext h4 h3)
  have hdim : Module.finrank ℂ (Space_1 N × (Fin (n + 1) → Space_1 N)) =
      Module.finrank ℂ ((Fin C.order_2 → ℂ) × Space_1 (n + 1) × (Fin (n + 1) → Space_1 N)) := by
    have := C.dim
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
    omega
  let e := (LinearMap.linearEquivOfInjective (D : _ →ₗ[ℂ] _) hinj hdim).toContinuousLinearEquiv
  have he : (e : (Space_1 N × (Fin (n + 1) → Space_1 N)) →L[ℂ] _) = D := ContinuousLinearMap.ext fun x => rfl
  have hstrict : HasStrictFDerivAt f (e : (Space_1 N × (Fin (n + 1) → Space_1 N)) →L[ℂ] _) (y, L) := by
    rw [he, ← hD.fderiv]; exact (period_pairing_add_left_1 _).hasStrictFDerivAt
  let local_pair_relation := hstrict.toOpenPartialHomeomorph f
  let O : Set (Space_1 N × (Fin (n + 1) → Space_1 N)) := {x | x.1 ≠ 0 ∧ MvPolynomial.eval x.1 h ≠ 0 ∧
    fderiv ℂ f x ∈ range ((↑) : ((Space_1 N × (Fin (n + 1) → Space_1 N)) ≃L[ℂ]
      ((Fin C.order_2 → ℂ) × Space_1 (n + 1) × (Fin (n + 1) → Space_1 N))) → _ →L[ℂ] _)}
  have hfd : Continuous (fderiv ℂ f) := by
    have hf' : AnalyticOnNhd ℂ f univ := fun x _ => period_pairing_add_left_1 x
    exact continuous_iff_continuousAt.2 fun x => ((hf'.fderiv_of_isOpen isOpen_univ) x (mem_univ x)).continuousAt
  have hO : IsOpen O := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Continuous.comp (MvPolynomial.continuous_eval (p := h)) continuous_fst) continuous_const).inter
      (ContinuousLinearEquiv.isOpen.preimage hfd))
  let R := local_pair_relation.restrOpen O hO
  have hR : ∀ x, R x = f x := fun x => rfl
  have hfy : f (y, L) = (0, (fun a => L a ⬝ᵥ y), L) := by
    simp only [f, Prod.mk.injEq, and_true, and_true]
    exact funext fun a => hy.2 (μ a)
  have hsrc : (y, L) ∈ R.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy.1, hh, e, he.trans hD.fderiv.symm⟩
  refine ⟨R.source, {w | ((0 : Fin C.order_2 → ℂ), w) ∈ R.target}, fun w => (R.symm (0, w)).1, R.open_source, hsrc,
    R.open_target.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_⟩
  · show (0, ((fun a => L a ⬝ᵥ y), L)) ∈ R.target
    rw [← hfy, ← hR]; exact R.map_source hsrc
  · intro p q L' hp hq hpS h_mem_1460 hpq
    have hf2 : R (p, L') = R (q, L') := by
      rw [hR, hR]
      simp only [f, Prod.mk.injEq, and_true]
      exact ⟨funext fun a => (hp.2 (μ a)).trans (hq.2 (μ a)).symm, funext hpq⟩
    exact congrArg Prod.fst (R.injOn hpS h_mem_1460 hf2)
  · intro w hw
    have hz : R.symm (0, w) ∈ R.source := R.map_target hw
    have hfz : f (R.symm (0, w)) = (0, w) := R.right_inv hw
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    obtain ⟨-, coordinate_height_bound_one, hz2, i, hi⟩ := hz
    have hz3 : (R.symm (0, w)).2 = w.2 := congrArg (fun u => u.2.2) hfz
    refine ⟨?_, cone_vanishing_of_selected C hμ coordinate_height_bound_one hz2 fun a => congrFun (congrArg (fun u => u.1) hfz) a, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Space_1 (n + 1) × (Fin (n + 1) → Space_1 N) => ((0 : Fin C.order_2 → ℂ), w)) w :=
        analyticAt_const.prod analyticAt_id
      have h2 : AnalyticAt ℂ R.symm (0, w) := R.analyticAt_symm hw (period_pairing_add_left_1 _) hi.symm
      exact analyticAt_fst.comp (h2.comp h1)
    · have : ((R.symm (0, w)).1, w.2) = R.symm (0, w) := Prod.ext rfl hz3.symm
      rw [this]; exact R.map_target hw
    · intro a
      have := congrFun (congrArg (fun u => u.2.1) hfz) a
      simp only [f] at this
      rw [← hz3]; exact this

private lemma is_compact_cone_tangent_frames (C : Cone N n) (T : ℝ) :
    IsCompact {x : Space_1 N × (Fin (n + 1) → Space_1 N) × (Fin (n + 1) → Space_1 N) |
      (∀ j, MvPolynomial.eval x.1 (C.eqn j) = 0) ∧ (∀ b j, prime_factors_at_chart (C.eqn j) x.1 ⬝ᵥ x.2.2 b = 0) ∧
      ‖x.1‖ ≤ T ∧ 1 ≤ T * ‖x.1‖ ∧ ‖x.2.2‖ ≤ T ∧ ‖x.2.1‖ ≤ T ∧
      ∀ a b, x.2.1 a ⬝ᵥ x.2.2 b = if a = b then 1 else 0} := by
  have hg : ∀ j, Continuous fun p : Space_1 N => prime_factors_at_chart (C.eqn j) p := fun j =>
    continuous_pi fun i => MvPolynomial.continuous_eval _
  have hL : Continuous fun x : Space_1 N × (Fin (n + 1) → Space_1 N) × (Fin (n + 1) → Space_1 N) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have hB : Continuous fun x : Space_1 N × (Fin (n + 1) → Space_1 N) × (Fin (n + 1) → Space_1 N) => x.2.2 :=
    continuous_snd.comp continuous_snd
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [ofPred_and, ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun j =>
        isClosed_eq ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const) <|
      IsClosed.inter (isClosed_iInter fun b => isClosed_iInter fun j =>
        isClosed_eq (((hg j).comp continuous_fst).dotProduct ((continuous_apply b).comp hB)) continuous_const) <|
      IsClosed.inter (isClosed_le continuous_fst.norm continuous_const) <|
      IsClosed.inter (isClosed_le continuous_const (continuous_const.mul continuous_fst.norm)) <|
      IsClosed.inter (isClosed_le hB.norm continuous_const) <|
      IsClosed.inter (isClosed_le hL.norm continuous_const) <|
      isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (((continuous_apply a).comp hL).dotProduct ((continuous_apply b).comp hB)) continuous_const
  · refine (isBounded_closedBall (x := 0) (r := T)).subset fun x hx => ?_
    obtain ⟨-, -, h1, -, h3, h4, -⟩ := hx
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff]
    exact ⟨h1, h4, h3⟩

private lemma is_compact_cone_dual_frames (C : Cone N n) (T : ℝ) :
    IsCompact {k : Space_1 N × (Fin (n + 1) → Space_1 N) | ∃ B, C.IntegralDifferentialBasis k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} := by
  convert (is_compact_cone_tangent_frames C T).image (f := fun x => (x.1, x.2.1)) (by fun_prop) using 1
  ext ⟨y, L⟩
  simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨B, ⟨⟨-, hy⟩, htan, -⟩, h1, h2, h3, h4, hd⟩
    exact ⟨y, L, B, ⟨hy, fun b j => htan b j, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
  · rintro ⟨y', L', B, ⟨hy, htan, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
    refine ⟨B, ⟨⟨?_, hy⟩, fun b j => htan b j, ?_⟩, h1, h2, h3, h4, hd⟩
    · rintro rfl
      norm_num at h2
    · rw [Fintype.linearIndependent_iff]
      intro c hc a
      have := congrArg (fun v => L' a ⬝ᵥ v) hc
      simpa [dotProduct_sum, dotProduct_smul, hd] using this

theorem analytic_continuity_condition_holds : analytic_local_section_of_differentiability := by
  classical
  intro hC N n C T
  set K : Set (Space_1 N × (Fin (n + 1) → Space_1 N)) := {k | ∃ B, C.IntegralDifferentialBasis k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} with h_loc_10744
  have hK : IsCompact K := is_compact_cone_dual_frames C T
  have hloc : ∀ k ∈ K, ∃ (S : Set (Space_1 N × (Fin (n + 1) → Space_1 N)))
      (W : Set (Space_1 (n + 1) × (Fin (n + 1) → Space_1 N))) (g : Space_1 (n + 1) × (Fin (n + 1) → Space_1 N) → Space_1 N),
      IsOpen S ∧ k ∈ S ∧ IsOpen W ∧ ((fun a => k.2 a ⬝ᵥ k.1), k.2) ∈ W ∧
      (∀ p q L', p ∈ C.homogeneous_system_of_integral_extension → q ∈ C.homogeneous_system_of_integral_extension → (p, L') ∈ S → (q, L') ∈ S → (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.homogeneous_system_of_integral_extension ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
    rintro ⟨y, L⟩ ⟨B, hB, -, -, -, -, hL⟩
    exact exists_analytic_cone_neighborhoods hC C hB hL
  choose! S W g hSo h_mem_802 h_loc_22970 h_loc_1877 h_ne_zero_275 hW using hloc
  have h_subset_74 : ∀ k ∈ K, k.1 ∈ C.homogeneous_system_of_integral_extension := fun k ⟨B, hB, _⟩ => hB.1
  obtain ⟨μ, hμ, hμK⟩ := lebesgue_number_lemma_of_metric hK (c := fun k : K => S k) (fun k => hSo k k.2)
    (fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, h_mem_802 k hk⟩)
  have uniq : ∀ k ∈ K, ∀ p q L', p ∈ C.homogeneous_system_of_integral_extension → q ∈ C.homogeneous_system_of_integral_extension → dist p k.1 < μ → dist q k.1 < μ → dist L' k.2 < μ →
      (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q := by
    intro k hk p q L' hp hq hpk h_ne_zero_1187 h_loc_21788 hpq
    obtain ⟨i, hi⟩ := hμK k hk
    exact h_ne_zero_275 i i.2 p q L' hp hq (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt hpk h_loc_21788))
      (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt h_ne_zero_1187 h_loc_21788)) hpq
  let Num_100 : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N → Prop := fun q p =>
    p ∈ C.homogeneous_system_of_integral_extension ∧ dist p q.1 < μ / 2 ∧ ∀ a, q.2.1 a ⬝ᵥ (p - q.1) = q.2.2 a
  let E : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 N := fun q =>
    if h : ∃ p, Num_100 q p then h.choose else q.1
  have hE : ∀ q, (∃ p, Num_100 q p) → Num_100 q (E q) := fun q h => by
    simp only [E, h, ↓reduceDIte]; exact h.choose_spec
  have h_loc_12885 : ∀ q p, Num_100 q p → (∀ p', Num_100 q p' → p' = p) → E q = p := fun q p hp hu => hu _ (hE q ⟨p, hp⟩)
  let τ : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) → Space_1 (n + 1) × (Fin (n + 1) → Space_1 N) :=
    fun q => (fun a => q.2.1 a ⬝ᵥ q.1 + q.2.2 a, q.2.1)
  have hτ : ∀ q, AnalyticAt ℂ τ q := by
    intro q
    have hf : AnalyticAt ℂ (fun q : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) => q.1) q := analyticAt_fst
    have hs : AnalyticAt ℂ (fun q : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) => q.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ht : AnalyticAt ℂ (fun q : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) => q.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have h0 := analyticAt_pi_iff.1 hf
    have h2 := analyticAt_pi_iff.1 ht
    have h1 : ∀ a i, AnalyticAt ℂ (fun q : Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1) => q.2.1 a i) q :=
      fun a i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hs a) i
    refine AnalyticAt.prod ?_ hs
    rw [analyticAt_pi_iff]
    intro a
    simp only [dotProduct]
    exact (Finset.analyticAt_fun_sum _ fun i _ => (h1 a i).fun_mul (h0 i)).fun_add (h2 a)
  have h_mem_70 : ∀ k ∈ K, g k ((fun a => k.2 a ⬝ᵥ k.1), k.2) = k.1 := by
    intro k hk
    obtain ⟨-, h2, h3, h4⟩ := hW k hk _ (h_loc_1877 k hk)
    exact h_ne_zero_275 k hk _ _ _ h2 (h_subset_74 k hk) h3 (h_mem_802 k hk) h4
  let U : Space_1 N × (Fin (n + 1) → Space_1 N) → Set (Space_1 N × (Fin (n + 1) → Space_1 N) × Space_1 (n + 1)) := fun k =>
    {q | dist q.1 k.1 < μ / 4} ∩ {q | dist q.2.1 k.2 < μ} ∩ τ ⁻¹' (W k ∩ g k ⁻¹' ball k.1 (μ / 4))
  have hUo : ∀ k ∈ K, IsOpen (U k) := by
    intro k hk
    refine ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    have mem_bot_of_is_algebraic : ContinuousOn (g k) (W k) := fun w hw => (hW k hk w hw).1.continuousAt.continuousWithinAt
    exact (mem_bot_of_is_algebraic.isOpen_inter_preimage (h_loc_22970 k hk) isOpen_ball).preimage
      (continuous_iff_continuousAt.2 fun q => (hτ q).continuousAt)
  have h_mem_1709 : ∀ k ∈ K, ∀ q ∈ U k, Num_100 q (g k (τ q)) ∧ E q = g k (τ q) := by
    intro k hk q hq
    obtain ⟨⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩, hqW, h_loc_9598⟩ := hq
    change dist q.1 k.1 < μ / 4 at tangent_size_one_of_height_axioms
    change dist q.2.1 k.2 < μ at rat_norm_inv_two_le_one
    rw [mem_preimage, mem_ball] at h_loc_9598
    obtain ⟨-, hp, -, h_loc_4213⟩ := hW k hk _ hqW
    have h_loc_16521 : ∀ a, q.2.1 a ⬝ᵥ g k (τ q) = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := h_loc_4213
    have key : ∀ p', Num_100 q p' → ∀ a, q.2.1 a ⬝ᵥ p' = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := by
      intro p' hp' a
      have := hp'.2.2 a
      rw [dotProduct_sub] at this
      rw [← this]; ring
    have hlo_168 : Num_100 q (g k (τ q)) := ⟨hp, by linarith [dist_triangle (g k (τ q)) k.1 q.1, dist_comm q.1 k.1],
      fun a => by rw [dotProduct_sub, h_loc_16521 a]; ring⟩
    refine ⟨hlo_168, h_loc_12885 q _ hlo_168 fun p' hp' => uniq k hk p' _ q.2.1 hp'.1 hp ?_ ?_ rat_norm_inv_two_le_one fun a => by
      rw [key p' hp' a, h_loc_16521 a]⟩
    · linarith [dist_triangle p' q.1 k.1, hp'.2.1]
    · linarith
  have hK0 : IsCompact ((fun k : Space_1 N × (Fin (n + 1) → Space_1 N) => (k.1, k.2, (0 : Space_1 (n + 1)))) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨ε, hε, h_loc_477⟩ := lebesgue_number_lemma_of_metric hK0 (c := fun k : K => U k) (fun k => hUo k k.2) (by
    rintro _ ⟨k, hk, rfl⟩
    refine mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩
    have h_loc_11977 : τ (k.1, k.2, 0) = ((fun a => k.2 a ⬝ᵥ k.1), k.2) := by simp [τ]
    refine ⟨⟨by simp; positivity, by simp; positivity⟩, ?_, ?_⟩ <;> simp only [mem_preimage, h_loc_11977]
    · exact h_loc_1877 k hk
    · rw [h_mem_70 k hk]; exact mem_ball_self (by positivity))
  refine ⟨ε / 2, by positivity, E, ?_⟩
  intro y B L hB hyT h_loc_2078 h_le_5528 h_ne_zero_522 hL
  have hk : (y, L) ∈ K := ⟨B, hB, hyT, h_loc_2078, h_le_5528, h_ne_zero_522, hL⟩
  refine ⟨?_, fun v wed_100 => ?_⟩
  · have hlo_168 : Num_100 (y, L, 0) y := ⟨hB.1, by simp; positivity, fun a => by simp⟩
    refine h_loc_12885 _ y hlo_168 fun p' hp' => uniq (y, L) hk p' y L hp'.1 hB.1 ?_ (by simp; positivity)
      (by simp; positivity) fun a => ?_
    · have := hp'.2.1
      simp only at this ⊢
      linarith
    · have := hp'.2.2 a
      rw [dotProduct_sub] at this
      simpa [sub_eq_zero] using this
  · obtain ⟨i, hi⟩ := h_loc_477 (y, L, 0) ⟨(y, L), hk, rfl⟩
    have hsub : ball (y, L, v) (ε / 2) ⊆ U i := fun q hq => hi (by
      rw [mem_ball] at hq ⊢
      have : dist (y, L, v) (y, L, (0 : Space_1 (n + 1))) ≤ ε / 2 := by
        simpa [Prod.dist_eq] using wed_100
      linarith [dist_triangle q (y, L, v) (y, L, 0)])
    have hxU := hsub (mem_ball_self (by positivity))
    obtain ⟨hlo_168, h_loc_4299⟩ := h_mem_1709 i i.2 _ hxU
    have heq : (fun q => g i (τ q)) =ᶠ[𝓝 (y, L, v)] E :=
      eventually_of_mem (ball_mem_nhds _ (by positivity)) fun q hq => (h_mem_1709 i i.2 q (hsub hq)).2.symm
    rw [h_loc_4299]
    exact ⟨((hW i i.2 _ hxU.2.1).1.comp (hτ _)).congr heq, hlo_168.1, hlo_168.2.2⟩

end w_arith.Hyperbolic_1
