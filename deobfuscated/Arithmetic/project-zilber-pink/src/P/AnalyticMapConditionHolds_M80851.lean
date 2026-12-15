import P.AnalyticLocalSection_M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

private lemma derivative_ne_zero_of_bezout {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : residue_weighted_subobject P w y = 0) :
    residue_weighted_subobject (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => residue_weighted_subobject R w y) huv
  simp only [residue_weighted_subobject, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem analytic_map_condition_holds_1 : weierstrass_of_torsion_and_differential := by
  intro analytic_geometry finite_analytic_condition_5 g m d e _ _ _ U Q wei_121 q0 hme_100
  classical
  obtain ⟨hh, h_mem_2487, scaled_root_bound⟩ := hme_100
  have has_deriv_at_radial_eval : ∀ j, residue_weighted_subobject (Polynomial.derivative (Q.P j)) wei_121 (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => derivative_ne_zero_of_bezout _ _ (Q.sep j) wei_121 _ hh (scaled_root_bound j)
  choose y h_arg_12525 h_ne_zero_440 _ h_arg_2375 using fun j => analytic_geometry d (Q.P j) wei_121 _ (scaled_root_bound j) (has_deriv_at_radial_eval j)
  obtain ⟨f, hf⟩ := U.scalar_eq_zero_of_tangent_relation q0.1 h_mem_2487
  have h_analytic_50 : AnalyticAt ℂ U.x q0.1 := U.ana_103 q0.1 h_mem_2487
  have h_analytic_56 : AnalyticAt ℂ (fun v (p : right_index_finset g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp h_analytic_50 (f p)
  obtain ⟨ψ, h_arg_1994, hψφ, -⟩ := finite_analytic_condition_5 (right_index_finset g) (fun v p => U.x v (f p)) q0.1 h_analytic_56 hf
  have combine_arithmetic_bounds : (fun w (p : right_index_finset g) => y (Sum.inl (f p)) w) wei_121 = fun p => U.x q0.1 (f p) := by
    funext p
    exact h_ne_zero_440 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (h_arg_1994.comp_of_eq (analyticAt_pi_iff.mpr fun p => h_arg_12525 _) combine_arithmetic_bounds) ?_
    exact analyticAt_pi_iff.mpr fun k => h_arg_12525 _
  · refine Prod.ext ?_ (funext fun k => h_ne_zero_440 (Sum.inr k))
    show ψ ((fun w (p : right_index_finset g) => y (Sum.inl (f p)) w) wei_121) = q0.1
    rw [combine_arithmetic_bounds]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × EquivariantFiltrationFamily g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (wei_121, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp h_analytic_50 i).continuousAt).comp (x := (wei_121, q0))
          (f := fun p : (d → ℂ) × EquivariantFiltrationFamily g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (h_arg_2375 j)
    have hlo_120 := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (wei_121, q0)) hψφ
    filter_upwards [hroots, hlo_120] with p hp h_loc_9 hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := h_loc_9.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end finite_scale_index.holds_after_finite_extension
