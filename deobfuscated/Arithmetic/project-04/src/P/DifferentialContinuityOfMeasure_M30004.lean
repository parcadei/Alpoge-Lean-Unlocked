import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace differential_continuity_of_measure

theorem vector_bound_nonneg {m : ℕ} (v : Space_1 m) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem continuous_radical_certificate {m : ℕ} : Continuous (exists_bounded_radical_certificate : Space_1 m → ℝ) := by
  unfold exists_bounded_radical_certificate
  fun_prop

theorem last_coordinate_certificate_le {n : ℕ} (w : Space_1 (n + 1)) :
    exists_bounded_radical_certificate (fun _ : Fin 1 => w (Fin.last n)) ≤ exists_bounded_radical_certificate w := by
  unfold exists_bounded_radical_certificate
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem pullback_weight_le {X : Type} {n : ℕ} (V : BoundaryClosedFlags X (n + 1))
    (L : Space_1 (n + 1) × Space_1 (n + 1)) (x : X) : (V.exists_branched_fibers_and_pullback L).α x ≤ V.α x := by
  show Real.log (1 + exists_bounded_radical_certificate (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + exists_bounded_radical_certificate (V.p x))
  have h0 := vector_bound_nonneg (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := last_coordinate_certificate_le (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem weighted_integral_mono {X : Type} {n : ℕ} (V : BoundaryClosedFlags X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.paired_integrals_eq_diagonal g ≤ V.paired_integrals_eq_diagonal h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end differential_continuity_of_measure

theorem differential_continuity_of_measure : differential_continuity_condition_44 := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [exists_finite_coordinates_of_rel_prime, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have exists_bounded_automorphy_factor_1 := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.analytic_family_specialization_1 (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have eval2_smul_of_is_homogeneous := hS (n + 1) X U _ hU hg hm
    rw [exists_finite_coordinates_of_rel_prime, Filter.eventually_bind]
    filter_upwards [exists_bounded_automorphy_factor_1.1, eval2_smul_of_is_homogeneous] with a ha parabolic_automorphism_of_scale
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : Space_1 (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have exists_ad_nilpotent_eigenvector_of_row_pairings : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + exists_bounded_radical_certificate (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (differential_continuity_of_measure.continuous_radical_certificate.comp_continuousOn exists_ad_nilpotent_eigenvector_of_row_pairings)
      refine (hn.log fun x _ => ?_).mono hsub
      have := differential_continuity_of_measure.vector_bound_nonneg (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have h_loc_18941 : (U.slice a).paired_integrals_eq_diagonal
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have h_loc_24996 : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + exists_bounded_radical_certificate ((U.slice a).p x) := by
          have := differential_continuity_of_measure.vector_bound_nonneg ((U.slice a).p x)
          linarith
        rw [Real.exp_add, BoundaryClosedFlags.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [h_loc_24996]
      exact parabolic_automorphism_of_scale
    have key := ih X (U.slice a) _ (exists_bounded_automorphy_factor_1.2 a ha).1 hcont h_loc_18941
    filter_upwards [key] with L h_loc_4295
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (differential_continuity_of_measure.weighted_integral_mono _ fun x => ?_) h_loc_4295
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := differential_continuity_of_measure.pullback_weight_le (U.slice a) L x
    push_cast
    linarith

end w_arith.PolynomialLinearAlgebra_1.Count_1
