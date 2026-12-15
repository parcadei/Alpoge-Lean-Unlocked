import P.AnalyticLocalSection_M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

private lemma continuous_nested_eval {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => residue_weighted_subobject P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => residue_weighted_subobject P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold residue_weighted_subobject
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma uniformization_filtration_estimate {g : TranslatedThresholdFamily} {m e : Type} [Fintype m] [Fintype e] (U : siegel_uniformization_1 g m)
    {q : EquivariantFiltrationFamily g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : EquivariantFiltrationFamily g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.ana_103 _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma exists_filtration_neighborhood {g : TranslatedThresholdFamily} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : weierstrass_arithmetic_condition_12) (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ)
    (hw0 : MvPolynomial.eval wei_121 Q.h ≠ 0) (q : EquivariantFiltrationFamily g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 wei_121, ∃ O : Set (EquivariantFiltrationFamily g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, Com_101 U Q w q' → q' = σ w := by
  by_cases hs : Com_101 U Q wei_121 q
  · obtain ⟨σ, hσ, h_le_6533, hloc⟩ := hA g m d e U Q wei_121 q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, h_mem_2459⟩ := _root_.eventually_nhds_iff.1 hpb
    have h_mem_2487 : ∀ᶠ w in 𝓝 wei_121, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) wei_121 := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [h_le_6533]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and h_mem_2487),
      O, hOo, h_mem_2459, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' hme_100 => hp hw.1 (hO q' hq') hme_100⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, residue_weighted_subobject (Q.P j) wei_121 (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have co_mul_vec_eq_map_of_real_mul_vec : ContinuousAt (fun p : (d → ℂ) × EquivariantFiltrationFamily g e => Sum.elim (U.x p.2.1) p.2.2 j) (wei_121, q) :=
      ContinuousAt.comp (g := fun q' : EquivariantFiltrationFamily g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (uniformization_filtration_estimate U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × EquivariantFiltrationFamily g e => residue_weighted_subobject (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (wei_121, q) :=
      (continuous_nested_eval (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × EquivariantFiltrationFamily g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk co_mul_vec_eq_map_of_real_mul_vec)
    have eva_108 := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at eva_108
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eva_108
    obtain ⟨O, hO, hOo, h_mem_2459⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, h_mem_2459, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' hme_100 => (hp hw (hO q' hq') (hme_100.2.2 j)).elim⟩⟩

theorem analytic_map_continuous : continuous_parameter_condition := by
  intro hA hB g m d e _ _ _ U Q wei_121 hw0
  obtain ⟨K, hK, h_subset_14, exi_115⟩ := hB g m d e U Q wei_121 hw0
  choose N hN O hO h_mem_2459 σ hσ h_loc_8744 using
    fun q : K => exists_filtration_neighborhood hA U Q wei_121 hw0 q.1 (h_subset_14 q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, h_mem_2459 ⟨q, hq⟩⟩)
  have szp_100 : ∀ᶠ w in 𝓝 wei_121, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, Com_101 U Q w q → ∃ γ ∈ U.Γ, exists_rational_matrix_polynomials γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (exi_115.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 szp_100
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball wei_121 r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => h_loc_8744 i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, h_mem_88⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, h_arg_2536⟩ := Set.mem_iUnion₂.1 (ht h_mem_88)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, h_arg_2536⟩

end finite_scale_index.holds_after_finite_extension
