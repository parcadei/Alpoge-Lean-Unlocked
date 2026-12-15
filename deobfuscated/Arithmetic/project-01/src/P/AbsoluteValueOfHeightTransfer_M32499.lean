import P.InseparableResidueComparison_M45289
import P.ExistsMonicDivisionDegreeBound_M55046
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open prime_level_subgroup_1

theorem absolute_value_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_integrality_condition_40 := fun _ e => by
  have ad := fun {f g} a b => ((e.primitive_recursive f g).2 a b).1
  have mu := fun {f g} a b => ((e.primitive_recursive f g).2 a b).2.1
  have chart_linear_comp_eq_transition := fun {f g} a b => ((e.primitive_recursive f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.primitive_recursive _ _).2 i i).2.2.2
    (mu (chart_linear_comp_eq_transition (ad i (.const 1)) i) (ad (mu (mu i i) (chart_linear_comp_eq_transition (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v eta_100 o s _ wed_100
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := exists_exponential_counting_parameters s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have wei_121 : w 0 ≤ 1 := by simp
  refine ⟨fun commuting_span_involution_bound Λ h_loc_22879 hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun commuting_span_involution_bound hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.finite_abs_value_condition _ _ K k h _ _ _ w commuting_span_involution_bound fun _ => wei_121).2 hw
    refine (embedding_norm_bound_of_galois_bounds (wed_100 j) (fun L => (one_mul _).symm.trans_le (exi_104 (Nat.cast_nonneg _) (hj (o, L) wei_121))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans h_loc_22879) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.finite_abs_value_condition _ _ K k h _ _ _ w commuting_span_involution_bound fun _ => wei_121).1 hw
    rw [← mul_assoc]
    refine valuation_column_sum_le_pow hw (wed_100 j) (zero_le_one.trans h_loc_22879) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact exi_104 zero_le_one (((exists_monic_division_degree_bound hw d).trans (hj (o, L) wei_121)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.finite_abs_value_condition _ _ K k h _ _ _ w commuting_span_involution_bound hy).1 hw
    have one := fun u => (c1.ge.trans (exists_monic_division_degree_bound hw d)).trans (hj u wei_121)
    refine (valuation_column_sum_le_pow hw (wed_100 j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (exi_104 zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (tuple_eval (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (tuple_eval (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [tuple_eval, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end ProjectiveVarieties_1.E
