import P.NumberFieldCoordinateConditions_M10948

noncomputable section

namespace w_arith.EffectiveForm_1

open V.SchemeSetting_1 SearchHeights_1 integrality_reduction

theorem integrality_reduction_holds : integrality_reduction := by
  intro T hK height_bound h_arg_5704 α _ R hR
  obtain ⟨E, hE, h_loc_3017⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.computable_witness_eq (prime_power_window_re_pred T hE) (exists_prime_power_window_1 T hK height_bound h_arg_5704 E)
  refine uniform_padic_predicate_congr (T.computation_data.any (R := fun (b : α × LatticeSpanningWitness) x => GeneratedFunctionAlgebra b.2 x)
    (T.computation_data.comp (generated_algebra_sequence_relation T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp h_le_3616 => ?_, fun o ho h_arg_12284 => hno ⟨o, ho, h_arg_12284⟩⟩
    obtain ⟨θ, hθ⟩ := exists_complex_root_of_leading_term _ h_le_3616.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (bound_of_adjoint_spectral_condition θ x)
    refine ⟨h_le_3616, hθ, ?_⟩
    by_contra szp_100
    push Not at szp_100
    exact hx ((h_loc_3017 a x).2 ⟨fun j => (p.2.2.1.getD j []).val (bound_of_adjoint_spectral_condition θ x) / p.2.2.2.1.val x, szp_100⟩)
  · rintro ⟨o, ho, h_arg_12284⟩ hx
    exact hO o ho x ⟨h_arg_12284, (h_loc_3017 a x).1 hx⟩

end w_arith.EffectiveForm_1
