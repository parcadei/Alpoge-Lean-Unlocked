module
public import P.DedekindIdealConditionHolds_M78151
public import P.ConductorConditionHolds_M80001

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound
open NumberField IsDedekindDomain

theorem dedekind_bound_of_extension (h_arg_1959 : arithmetic_dedekind_extension_condition) (h_arg_1360 : place_bound_under_extension) :
    dedekind_ideal_bound_of_arithmetic_hypotheses := by
  intro h_loc_5469 h_loc_18171 h_arg_12851 h_arg_9594 hUp h_loc_14658 h_arg_14125 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_lt_505 hy _ hInt
    h_loc_12608 complex_function_pairing halg
  have denominator_mul_height_le_prod : ∃ x : Fin g → evaluation_field hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : evaluation_field hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := h_arg_1959 h_loc_5469 h_loc_18171 h_arg_9594 hUp g M hM L F ρ δ h_lt_505 h_loc_12608 halg denominator_mul_height_le_prod
  obtain ⟨L₁, _, _, a₁, h⟩ := conductor_condition_holds L (evaluation_field hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => derivation_rank_field_extension_bound hM ρ δ K' w') S hS
    (fun w _ => h_arg_1360 h_loc_18171 hUp h_loc_14658 h_arg_14125 g M hM L F ρ δ h_lt_505 h_loc_12608 halg denominator_mul_height_le_prod w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have h_loc_6251 : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst h_loc_6251
  exact dedekind_ideal_condition_13.dedekind_ideal_condition_holds_4 h_arg_12851 g M hM L y F ρ m m₀ a N₁ δ hy hInt complex_function_pairing halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound
