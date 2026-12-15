import P.SmallRangeSequence_M91970
import P.ExistsColumnChoiceForDetProduct_M95329

open MeasureTheory Metric Filter Topology w_arith w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1
open DifferentiableAt_1

theorem measure_bound_of_smooth : SmoothHypersurfaceEstimates → mv_polynomial_continuity_condition_1 := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, bounded_complexity_of_uniform_implication, m, tb⟩ := z.exists_real_pair_transform_of_imaginary_part n Z
  obtain ⟨-, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := z.local_trivialization_of_constant_fibers n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := mul_vec_eq_zero_of_det_ne_zero.exists
  have gp : ∀ a, ∀ q ∈ Z.homogeneous_system_of_integral_extension, 0 < Z.field_tower_derivation_property_of_uniformity a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have h_loc_25147 := fun p (hp : p ∈ Z.homogeneous_system_of_integral_extension) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.analytic_measure_law (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have family_projection_1 := gp a' _ (m q hq).1
    obtain ⟨r, tendsto_inv_pow_at_top_zero, B, hB⟩ := hb _ t s _ (mem_ball_self family_projection_1)
    exact exists_column_choice_for_det_product (o.mem_nhds hq) bounded_complexity_of_uniform_implication.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self family_projection_1) e) family_projection_1 tendsto_inv_pow_at_top_zero (fun i => hh i _ t s)
      (fun i => ((z.analytic_measure_law n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (differentiable_on_cons s.2.1) fun ξ hξ => (h_loc_25147 _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (h_loc_25147 p hp).1
  simpa only [(h_loc_25147 p hp).2, Fin.tail_cons] using this

end ProjectiveVarieties_1
