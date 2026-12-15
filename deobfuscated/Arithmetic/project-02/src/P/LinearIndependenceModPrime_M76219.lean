import P.AdmissibleSubobjectAction_M14858
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem linear_independence_mod_prime_2 : modular_basis_lifting_condition := by
  intro hA hM hF hL L Ω F _ _ _ _ _ _ t hb hg X b S M hm h_arg_5286 r q commuting_matrix_polynomial_relation hon
  have hV := hm.toCompatibleValuationReductions
  obtain ⟨-, -, -, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := hF L Ω F t hb hg X b S M hm
  have f2 := (hL L Ω F t hb hg X b S M hm).2
  have hq : ∀ j, q j ∈ X.R 2 0 := fun j => commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : ∀ y ∈ X.R 2 0, ∀ i, M.complex_differentiable_iff_antilinear_zero X 2 i y ≤ frame_valuation X 2 b.1 y := fun y hy i => by
    rw [lie_bracket_matrix_intertwine 2 one_le_two y hy]
    exact le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 2 i y) (mem_univ i)
  have h1 : ∀ j i, M.complex_differentiable_iff_antilinear_zero X 2 i (q j) ≤ 1 := fun j i => (hle _ (hq j) i).trans (hon.apply j).le
  have comb : ∀ (a : Fin r → Ω) (η : Fin r → L), (∀ j, b.1 (a j - algebraMap L Ω (η j)) < 1) →
      (∀ i, M.complex_differentiable_iff_antilinear_zero X 2 i (∑ j, a j • q j) ≤ 1) ∧ M.cusp_norm_bounds X 2 (∑ j, a j • q j) = ∑ j, η j • M.cusp_norm_bounds X 2 (q j) := by
    intro a η h
    have h2 : ∀ i, ∀ j ∈ univ, M.v i ((a j • q j) / X.D (M.z i) ^ (2 : ℤ)) ≤ 1 := fun i j _ => by
      have := b.1.map_add_le (h j).le (b.valuation_algebra_map_le_one (η j))
      rw [sub_add_cancel] at this
      rw [Algebra.smul_def, mul_div_assoc, map_mul, hV.ext]
      exact mul_le_one' this (h1 j i)
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, sum_div]
      exact (M.v i).map_sum_le (h2 i)
    · rw [AnalyticLocalSection.cusp_norm_bounds, sum_div, (hV.residue_sum_smul_2 _ _ (h2 i)).1, Finset.sum_apply]
      exact sum_congr rfl fun j _ => congrFun (f2 _ _ _ (h1 j) (h j)) i
  refine ⟨h1, Fintype.linearIndependent_iff.2 fun g hg j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · obtain ⟨c1, c2⟩ := comb (fun j => algebraMap L Ω (g j)) g fun j => by simp
    have curve_point_vanishing_of_fiber_hypotheses : frame_valuation X 2 b.1 (∑ j, algebraMap L Ω (g j) • q j) < 1 := by
      rw [lie_bracket_matrix_intertwine 2 one_le_two _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hq j)),
        Finset.sup_lt_iff (by exact zero_lt_one)]
      exact fun i _ => (hV.ad_mul_vec_eq_zero_map i _ (c1 i)).1 (congrFun (c2.trans hg) i)
    rw [hon] at curve_point_vanishing_of_fiber_hypotheses
    by_contra h
    exact (b.modular_multiplier_eq_one h).not_lt ((le_sup (f := fun j => b.1 (algebraMap     L Ω (g j))) (mem_univ j)).trans_lt curve_point_vanishing_of_fiber_hypotheses)
  · rintro _ ⟨j, rfl⟩
    have := (bracket_eq_zero_of_fixed 2 0 fun x hx => (hx rfl).elim).1 _ (hq j) (h1 j)
    rwa [show M.push 0 = 0 from funext M.eventual_estimate_of_galois_measure] at this
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, rfl⟩ := hM.exists_theta_mem_mul_with_smul_identity L Ω F t hb hg X b S M hm h_arg_5286 2 le_rfl y hy
    obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests y (commuting_matrix_polynomial_relation ▸ mixed_anticommutator_eq_scaled_delta)
    rw [hon] at y2
    choose η hη using fun j => (hA.mean L Ω t hb).residue b (a j)
      ((le_sup (f := fun j => b.1 (a j)) (mem_univ j)).trans y2)
    rw [(comb a η hη).2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
