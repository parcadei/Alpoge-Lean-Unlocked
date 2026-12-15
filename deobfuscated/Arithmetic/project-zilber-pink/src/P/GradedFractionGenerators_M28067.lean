import P.ContainsSpecialLinear_M76433

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.P
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

def GradedFractionGenerators (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ matrix_point_compatibility, φ u ≤ C * Real.exp (C * u.im)

theorem mul_exp_mono_1 {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem graded_generators_of_exp_bound {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ matrix_point_compatibility, φ u ≤ C * Real.exp (C * u.im)) : GradedFractionGenerators φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (mul_exp_mono_1 (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem GradedFractionGenerators.mono {φ ψ : ℂ → ℝ} (h : GradedFractionGenerators ψ) (k : ∀ u ∈ matrix_point_compatibility, φ u ≤ ψ u) : GradedFractionGenerators φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem graded_generators_const (c : ℝ) : GradedFractionGenerators fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem GradedFractionGenerators.add {φ ψ : ℂ → ℝ} (h : GradedFractionGenerators φ) (k : GradedFractionGenerators ψ) : GradedFractionGenerators fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, com_109, shifted_commutator_sandwich_eq_zero⟩ := k
  refine ⟨C + D, add_nonneg h0 com_109, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, shifted_commutator_sandwich_eq_zero u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b com_109]

theorem GradedFractionGenerators.mul {φ ψ : ℂ → ℝ} (h : GradedFractionGenerators φ) (k : GradedFractionGenerators ψ) (p : ∀ u, 0 ≤ ψ u) : GradedFractionGenerators fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, com_109, shifted_commutator_sandwich_eq_zero⟩ := k
  have cd := mul_nonneg h0 com_109
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (shifted_commutator_sandwich_eq_zero u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem analytic_order_sum {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, GradedFractionGenerators (φ i)) : GradedFractionGenerators fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using graded_generators_const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem graded_generators_eval_norm {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : GradedFractionGenerators fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    GradedFractionGenerators fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using graded_generators_const ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem root_abs_le_of_coeff_bound {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : residue_weighted_subobject P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have analytic_at_of_local_condition := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) analytic_at_of_local_condition
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) analytic_at_of_local_condition
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ analytic_at_of_local_condition)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have blm_100 := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have def_100 : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 blm_100
  refine def_100.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem coordinate_derivative_of_simple_root : continuous_differential_condition := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.inertia_action_of_finite_order
  have g1 : GradedFractionGenerators fun u => ‖(β u).1‖ := graded_generators_of_exp_bound fun u hu => (hC u hu).1
  have g2 : GradedFractionGenerators fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := graded_generators_of_exp_bound fun u hu => (hC u hu).2
  have lift_compatibility_of_intertwining : ∀ j, GradedFractionGenerators fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((analytic_order_sum (Finset.range (Q.P j).natDegree) _ fun i => graded_generators_eval_norm g1 ((Q.P j).coeff i)).mul
      ((graded_generators_eval_norm g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (graded_generators_const 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := root_abs_le_of_coeff_bound (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.ana_103 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := analytic_order_sum Finset.univ _ fun j : m => lift_compatibility_of_intertwining (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := lift_compatibility_of_intertwining (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem analytic_finite_family_condition_1 : special_linear_derivative_condition := by
  intro κ _ D f ho hc hf u v hu wed_100 hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have analytic_at_of_local_condition : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [analytic_at_of_local_condition]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (wed_100.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have IsQuasiperiodicLift : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (analytic_at_of_local_condition ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := IsQuasiperiodicLift.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [analytic_at_of_local_condition]; exact hxu)] at this
  exact hx.2 (analytic_at_of_local_condition ▸ this : f x = 0)

theorem analytic_family_condition_holds : analytic_family_condition_2 := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (right_index_finset G × coordinate_linear_map_2 G × coordinate_linear_map_2 G))
  let X : invariant_forms_submodule G → m ⊕ Option (right_index_finset G × coordinate_linear_map_2 G × coordinate_linear_map_2 G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have mem_sup_multiples_iff : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : invariant_forms_submodule G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, act_on_analytic_coordinates γ v ∈ C.W := fun γ hγ v wed_100 =>
    (mem_sup_multiples_iff _).2 ⟨(U.der_100 γ hγ v (C.sub wed_100)).1, by rw [(hI γ hγ v wed_100).1]; exact ((mem_sup_multiples_iff v).1 wed_100).2⟩
  let U' : siegel_uniformization_1 G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      valuation_compatibility_holds_2 := fun γ hγ v wed_100 => U.valuation_compatibility_holds_2 γ hγ v (C.sub wed_100)
      der_100 := fun γ hγ v wed_100 => ⟨st γ hγ v wed_100, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.der_100 γ hγ v (C.sub wed_100)).2, (hI γ hγ v wed_100).1, (hI γ hγ v wed_100).2]⟩
      ana_103 := fun v wed_100 => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.ana_103 v (C.sub wed_100)) j
        · exact (hδ v (C.sub wed_100)).inv ((mem_sup_multiples_iff v).1 wed_100).2
        · exact C.analytic_matrix_family p.1 p.2.1 p.2.2 v wed_100
      scalar_eq_zero_of_tangent_relation := fun v wed_100 => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.exists_chart_for_parameter_fiber v wed_100⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v wed_100 => (mem_sup_multiples_iff v).2 ⟨a1 wed_100.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v wed_100 hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := wed_100.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub wed_100) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (act_on_analytic_coordinates γ v)‖
          have evr_100 := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at evr_100
          have blm_100 : ‖δ v‖⁻¹ ≤ M := by simpa [X] using evr_100
          rw [(hI γ hγ v wed_100).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((mem_sup_multiples_iff v).1 wed_100).2)).1 blm_100 }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : LocalSiegelChart U' v1 :=
    { extended_automorphy_subgroup := C.extended_automorphy_subgroup
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      analytic_domain := fun i j => (C.analytic_domain i j).mono C.sub
      modular_action_equivariance := fun γ hγ v wed_100 => C.modular_action_equivariance γ hγ v (C.sub wed_100)
      flag := fun v wed_100 => C.flag v (C.sub wed_100)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      exists_chart_for_parameter_fiber := by simpa only [hx2] using C.exists_chart_for_parameter_fiber
      analytic_on_nhd := C.analytic_on_nhd
      ne := C.ne
      analytic_matrix_family := C.analytic_matrix_family
      conn := by simpa only [hx2] using C.conn
      exists_polynomial_relation_of_etale := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.exists_polynomial_relation_of_etale j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v wed_100 => ((mem_sup_multiples_iff v).1 wed_100).2
        · exact C.entry_polynomial_condition p.1 p.2.1 p.2.2
      entry_polynomial_condition := by simpa only [hx2] using C.entry_polynomial_condition }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem analytic_finite_family_bound : differential_family_condition_1 := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    valuation_compatibility_holds_2 := fun γ hγ v wed_100 => U.valuation_compatibility_holds_2 γ hγ v wed_100.1
    der_100 := fun γ hγ v wed_100 => ⟨⟨(U.der_100 γ hγ v wed_100.1).1, by rw [(hI γ hγ v wed_100.1 wed_100.2).1]; exact wed_100.2⟩, by
      simp only [(U.der_100 γ hγ v wed_100.1).2, (hI γ hγ v wed_100.1 wed_100.2).1, (hI γ hγ v wed_100.1 wed_100.2).2]⟩
    ana_103 := fun v wed_100 => AnalyticAt.pi ?_
    scalar_eq_zero_of_tangent_relation := fun v wed_100 => let ⟨f, hf⟩ := U.scalar_eq_zero_of_tangent_relation v wed_100.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.ana_103 v wed_100.1) j
    · exact (hδ v wed_100.1).inv wed_100.2
    · exact analyticAt_pi_iff.1 (hψ v wed_100) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v wed_100 => ⟨a1 wed_100.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v wed_100 hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := wed_100.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v wed_100.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (act_on_analytic_coordinates γ v)‖
      have blm_100 : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v wed_100.1 wed_100.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 wed_100.2)).1 blm_100

theorem analytic_at_mv_polynomial_eval_of_coords {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem analytic_at_polynomial_eval {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => residue_weighted_subobject P (ξ y) (φ y)) v := by
  simp only [residue_weighted_subobject, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analytic_at_mv_polynomial_eval_of_coords h _).fun_mul (k.fun_pow i)

theorem coordinate_condition_reindex {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : has_polynomial_relation_on D ξ φ) (e : d' ≃ d) :
    has_polynomial_relation_on D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, residue_weighted_subobject, residue_weighted_subobject, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem analytic_coordinates_reindex {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : analytic_coordinates_on D ξ) (e : d' ≃ d) :
    analytic_coordinates_on D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem eq_zero_of_inverse_eval {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem vanishing_transfers_to_residue_polynomial {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : residue_weighted_subobject P w y = 0) : residue_weighted_subobject Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => residue_weighted_subobject R w y) hc
  simp only [residue_weighted_subobject, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : siegel_uniformization_1 G m)

theorem analytic_at_chart_coordinates (f : right_index_finset G → m) {v : invariant_forms_submodule G} (wed_100 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.ana_103 v wed_100) (f p)

theorem exists_local_coordinate_inverse (analytic_finite_family : analytic_local_inverse_criterion) (f : right_index_finset G → m) {v : invariant_forms_submodule G} (wed_100 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : invariant_forms_submodule G → invariant_forms_submodule G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := analytic_finite_family _ _ v (analytic_at_chart_coordinates U f wed_100) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact wed_100))
end

theorem analytic_coordinates_of_injective_deriv : analytic_uniform_bound := by
  intro fill analytic_finite_family f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, wed_100, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analytic_at_mv_polynomial_eval_of_coords (U.ana_103 y hy) b) hc wed_100 ?_
    filter_upwards [(analytic_at_mv_polynomial_eval_of_coords (U.ana_103 v wed_100) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds wed_100] with y mixed_anticommutator_eq_scaled_delta y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left mixed_anticommutator_eq_scaled_delta
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (right_index_finset G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (right_index_finset G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (analytic_coordinates_reindex (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => coordinate_condition_reindex (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := exists_local_coordinate_inverse U analytic_finite_family f hv1 hi
    refine eq_zero_of_inverse_eval (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, residue_weighted_subobject P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, residue_weighted_subobject, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v wed_100 => ?_)
    rw [← ev]
    exact hP v wed_100
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.ana_103.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, wed_100, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v wed_100 (ball_subset_closedBall b)
    exact ⟨_, k, (U.der_100 γ hγ v wed_100).2⟩
  · rintro _ ⟨v, wed_100, rfl⟩ -
    let L : (Fin (Fintype.card (right_index_finset G)) → ℂ) →L[ℂ] invariant_forms_submodule G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using wed_100)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.ana_103 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.ana_103 v wed_100).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', ist_101⟩ := U.scalar_eq_zero_of_tangent_relation v wed_100
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at ist_101
    rw [d2.fderiv]
    intro a b k
    have shifted_commutator_sandwich_eq_zero : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have mul_106 : L a = L b := ist_101 (by simp only [ContinuousLinearMap.comp_apply, shifted_commutator_sandwich_eq_zero])
    funext i
    simpa [L] using congrFun mul_106 (e i)

theorem invariant_analytic_descent : analytic_local_bound := by
  intro finite_index_condition_51 polynomial_compatibility_14 analytic_finite_family c1 f1 f2 map_ring_bifiltration_exp_mul_exp definable_coordinate_bounds analytic_invariant_function_property G m _ U P f int_109 hc
  have part : ∀ j, has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (finite_index_condition_51 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (int_109.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : analytic_coordinates_on (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := analytic_coordinates_reindex s1 s.equivFin.symm
    have t2 : ∀ j, has_polynomial_relation_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      coordinate_condition_reindex (s2 j) s.equivFin.symm
    choose R local_pair_relation hR using t2
    obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [local_pair_relation j, j.elim])
    have bracket_quadratic_form_le : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      vanishing_transfers_to_residue_polynomial k (hR j z hz)
    obtain ⟨wei_121, σ, evr_100, blm_100⟩ := map_ring_bifiltration_exp_mul_exp G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) int_109.2.subset bracket_quadratic_form_le fun w hw => by
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 bracket_quadratic_form_le w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩
    have le : s.card ≤ Fintype.card (right_index_finset G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) wei_121) wei_121 :=
        (analyticAt_fst.comp evr_100).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.ana_103 _ blm_100.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) wei_121 d2 d1).unique
        ((hasFDerivAt_id wei_121).congr_of_eventuallyEq (blm_100.mono fun w hw => hw.2.2))
      have ist_101 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) wei_121) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) wei_121).toLinearMap) ist_101
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (right_index_finset G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, adjoint_relation_of_local_coordinates, hT⟩ := (f2 m _ P i int_109.1 t1 fun j => ⟨R j, local_pair_relation j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => adjoint_relation_of_local_coordinates
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v wed_100 => ?_⟩
    have map_zeta_ratio_inv_action := (MvPolynomial.mem_zeroLocus_iff.1 (int_109.2.superset ⟨v, wed_100, rfl⟩)) _ hT
    rw [residue_weighted_subobject, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← map_zeta_ratio_inv_action,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R local_pair_relation hR using part
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [local_pair_relation j, j.elim])
  have exists_local_modular_solution : ∀ p ∈ local_trivialization_of_constant_fibers U Q, Com_101 U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, adjoint_relation_of_local_coordinates, hT⟩ := analytic_invariant_function_property G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : conjugate_point_condition G (right_index_finset G) Empty => p.2.1) (hφ _ (exists_local_modular_solution p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (exists_local_modular_solution p hp).2.1) fun β hβ => ht _ (definable_coordinate_bounds G m _ Empty U Q _ β exists_local_modular_solution hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) adjoint_relation_of_local_coordinates,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => residue_weighted_subobject (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v wed_100 => analytic_at_polynomial_eval (analytic_at_chart_coordinates U f wed_100) (hφ v wed_100) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := exists_local_coordinate_inverse U analytic_finite_family f hv1 hi
  filter_upwards [a1, (analytic_at_chart_coordinates U f hv1).continuousAt.eventually a2.eventually_nhds] with v evr_100 blm_100
  simp only [residue_weighted_subobject, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    blm_100.self_of_nhds.1.prod analyticAt_const, by simp only [evr_100], ?_⟩
  filter_upwards [blm_100, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact vanishing_transfers_to_residue_polynomial k this
  · exact j.elim

end is_admissible_matrix.holds_for_admissible_forms.P
