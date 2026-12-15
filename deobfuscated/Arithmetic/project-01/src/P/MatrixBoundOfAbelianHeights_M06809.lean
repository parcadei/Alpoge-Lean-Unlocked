import P.SumLogNormLe_M35075
import P.NumberFieldIdealCondition_M15001
import P.ThetaValueEqPhaseMul_M08198

namespace NumberFieldEmbeddings_1

open IdealMatrices NumberField Module int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

theorem matrix_bound_of_abelian_heights (h : w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) : number_field_ideal_condition_6 := fun g ε hε => by
  obtain ⟨M, hM, h_loc_9582, C, hC⟩ := height_le_log_discriminant h g hε
  obtain ⟨Φ, hΦ⟩ := log_discriminant_bound_of_local_fixity
  refine ⟨M, hM, h_loc_9582, fun d m hm => ⟨number_field_degree_bound (g + M + d + m), (g + ε) * Φ (number_field_degree_bound (g + M + d + m)) +
    ((Finset.range (number_field_degree_bound (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x h_mem_2487 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, derivation_of_leibniz_1⟩ := frobenius_family_bound (n := Eff_100.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) h_loc_9582 good (b.bounded_doubled_coordinates hm q) (by omega) hm (by omega) fun _ => b.affine_lie_morphism_of_torsion_fixed hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg derivation_of_leibniz_1) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end NumberFieldEmbeddings_1
