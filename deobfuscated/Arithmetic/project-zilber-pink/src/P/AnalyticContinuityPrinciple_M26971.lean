import P.AnalyticLocalSection_M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

section
variable {g : TranslatedThresholdFamily} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma analytic_at_residue_weighted_subobject {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => residue_weighted_subobject P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => residue_weighted_subobject P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [residue_weighted_subobject, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma analytic_at_fractional_action (blo_104 : analytic_coordinate_action_laws) {γ : GermExpressionBound g} {q : EquivariantFiltrationFamily g e}
    (hd : projective_chart_valuation_estimate γ q.1) : AnalyticAt ℂ (exists_rational_matrix_polynomials (e := e) γ) q :=
  (((blo_104 g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma inverse_fractional_action (blo_104 : analytic_coordinate_action_laws) {γ : GermExpressionBound g} {q : EquivariantFiltrationFamily g e}
    (hd : projective_chart_valuation_estimate γ q.1) : exists_rational_matrix_polynomials γ⁻¹ (exists_rational_matrix_polynomials γ q) = q := by
  have h := (((blo_104 g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (blo_104 g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma fiberwise_relations_of_mem_trivialization {U : siegel_uniformization_1 g m} {Q : BlockNormalFormConditions d (m ⊕ e)} {p : conjugate_point_condition g d e}
    (hp : p ∈ local_trivialization_of_constant_fibers U Q) : Com_101 U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, exi_115⟩ := hp
  simpa [hσ] using exi_115.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma generic_relations_rational_matrix {U : siegel_uniformization_1 g m} {Q : BlockNormalFormConditions d (m ⊕ e)} {w : d → ℂ} {q : EquivariantFiltrationFamily g e} {γ : GermExpressionBound g}
    (hγ : γ ∈ U.Γ) (hs : Com_101 U Q w q) : Com_101 U Q w (exists_rational_matrix_polynomials γ q) := by
  obtain ⟨hh, h_mem_2487, hP⟩ := hs
  obtain ⟨h_loc_12475, hx⟩ := U.der_100 γ hγ q.1 h_mem_2487
  exact ⟨hh, h_loc_12475, fun j => by simpa [exists_rational_matrix_polynomials, hx] using hP j⟩

private lemma siegel_chart_local_compatibility {U : siegel_uniformization_1 g m} {Q : BlockNormalFormConditions d (m ⊕ e)} {wei_121 tez_100 : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → EquivariantFiltrationFamily g e} (hσ : AnalyticOnNhd ℂ σ (ball wei_121 r))
    (h_mem_2487 : ∀ w ∈ ball wei_121 r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball wei_121 r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : tez_100 ∈ ball wei_121 r) (exi_115 : ∀ᶠ w in 𝓝 tez_100, Com_101 U Q w (σ w)) :
    ∀ w ∈ ball wei_121 r, Com_101 U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, h_mem_2487 w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => residue_weighted_subobject (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball wei_121 r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.ana_103 _ (h_mem_2487 w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine analytic_at_residue_weighted_subobject (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have house_zero_2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball wei_121 r).isPreconnected
    hw1 (exi_115.mono fun w hw => hw.2.2 j)
  simpa using house_zero_2 hw

end

theorem analytic_continuity_principle : analytic_weight_condition := by
  intro blo_104 _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun wei_121 hw0 => ?_, fun p hp => ?_⟩
  · have hs := fiberwise_relations_of_mem_trivialization hp
    exact ⟨hs.1, fun γ hγ => U.valuation_compatibility_holds_2 γ hγ _ hs.2.1⟩
  · have hs := fiberwise_relations_of_mem_trivialization hp
    obtain ⟨σ, h_loc_16077, hσ, exi_115⟩ := hp
    have hd : projective_chart_valuation_estimate γ (σ p.1).1 := by
      rw [hσ]; exact U.valuation_compatibility_holds_2 γ hγ _ hs.2.1
    exact ⟨fun w => exists_rational_matrix_polynomials γ (σ w), (analytic_at_fractional_action blo_104 hd).comp h_loc_16077, by simp [hσ],
      exi_115.mono fun w hw => generic_relations_rational_matrix hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q wei_121 hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball wei_121 r, Com_101 U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨h_arg_11144, hme_100⟩, rfl⟩
      refine ⟨(hb b h_arg_11144).1, fun w hw => ⟨b.1, (hb b h_arg_11144).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using hme_100 w' hw'
    · intro p hp hp1
      have hs := fiberwise_relations_of_mem_trivialization hp
      obtain ⟨γ, hγ, b, h_arg_11144, hmem⟩ := hcov p.1 hp1 p.2 hs
      have h_loc_21449 := (hb b h_arg_11144).2.1
      have h_loc_23189 := fun w hw => ((hb b h_arg_11144).2.2 w hw).2
      obtain ⟨σ, h_loc_16077, hσ, exi_115⟩ := hp
      have hd : projective_chart_valuation_estimate γ (σ p.1).1 := by
        rw [hσ]; exact U.valuation_compatibility_holds_2 γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => exists_rational_matrix_polynomials γ (σ w)) p.1 :=
        ((analytic_at_fractional_action blo_104 hd).comp h_loc_16077).continuousAt
      have h_loc_19040 : ∀ᶠ w in 𝓝 p.1, exists_rational_matrix_polynomials γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (h_loc_21449.mem_nhds (by simpa [hσ] using hmem))
      have h_loc_15145 : ∀ᶠ w in 𝓝 p.1, Com_101 U Q w (b.1 w) := by
        filter_upwards [h_loc_19040, exi_115, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := generic_relations_rational_matrix hγ hws
        rwa [← h_loc_23189 w hw _ hwb hsa]
      have h_loc_19082 := siegel_chart_local_compatibility (hb b h_arg_11144).1 (fun w hw => ((hb b h_arg_11144).2.2 w hw).1) hball hp1 h_loc_15145
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨h_arg_11144, h_loc_19082⟩, rfl⟩, ?_⟩
      rw [← h_loc_23189 p.1 hp1 _ hmem (generic_relations_rational_matrix hγ hs), inverse_fractional_action blo_104 (U.valuation_compatibility_holds_2 γ hγ _ hs.2.1)]
  · have hs := fiberwise_relations_of_mem_trivialization hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, h_arg_11144, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (exists_rational_matrix_polynomials γ) p.2 :=
      (analytic_at_fractional_action blo_104 (U.valuation_compatibility_holds_2 γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (exists_rational_matrix_polynomials γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b h_arg_11144).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, h_loc_7045⟩ hww
    simp only at hww
    subst hww
    have hs1 := fiberwise_relations_of_mem_trivialization hq
    have det_eq_weight_two_minor := fiberwise_relations_of_mem_trivialization hq'
    have e1 := ((hb b h_arg_11144).2.2 w hw).2 _ hqb (generic_relations_rational_matrix hγ hs1)
    have e2 := ((hb b h_arg_11144).2.2 w hw).2 _ h_loc_7045 (generic_relations_rational_matrix hγ det_eq_weight_two_minor)
    have hlo_172 : q = q' :=
      calc q = exists_rational_matrix_polynomials γ⁻¹ (exists_rational_matrix_polynomials γ q) := (inverse_fractional_action blo_104 (U.valuation_compatibility_holds_2 γ hγ _ hs1.2.1)).symm
        _ = exists_rational_matrix_polynomials γ⁻¹ (exists_rational_matrix_polynomials γ q') := by rw [e1, e2]
        _ = q' := inverse_fractional_action blo_104 (U.valuation_compatibility_holds_2 γ hγ _ det_eq_weight_two_minor.2.1)
    rw [hlo_172]

end finite_scale_index.holds_after_finite_extension
