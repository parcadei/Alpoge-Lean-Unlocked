import P.Ground_M20203
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem finsupp_submodule_bound : finite_span_condition := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : Place_1 L (S.K i) => (⟨i, P⟩ : S.monodromy_comparison_condition) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have eventually_one_le_weighted_norm_sq : ∀ i P, S.component_divisor i P = if ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast then 1 else 0 := fun i P =>
    CartierDivisor.divisor_of_function_apply _ ((S.filtration_data_of_injective_cast.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (S.gen β) = (S.X β.1).K β.2 + S.component_divisor β.1 β.2 := fun β => by
    have p1 := β.2.rec_101 hC.algebraic_extension_condition_3
    have p0 := β.2.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
    obtain ⟨d0, d1⟩ := (S.X β.1).canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 β.2 p1
    rw [FiniteFieldFamily.gen, eventually_one_le_weighted_norm_sq, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 one_ne_zero d0, β.2.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]; ring⟩
  refine ⟨fun i => ?_, eventually_one_le_weighted_norm_sq, ge, fun n E q hE => ?_⟩
  · rw [FiniteFieldFamily.d, CartierDivisor.support_partial_degree_add, hC.algebraic_extension_condition_2, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_of_support_subset _
      (s := S.filtration_data_of_injective_cast.preimage _ (inj i).injOn) (fun P h => by simpa [eventually_one_le_weighted_norm_sq] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (eventually_one_le_weighted_norm_sq i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, FiniteFieldFamily.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.component_divisor i + E i)) → ∀ β ∈ S.filtration_data_of_injective_cast,
      β.2.finrank_le_sum_local_contributions 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((hC.algebraic_extension_condition_1 _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.valuation_pow_degree_le_of_total_degree_le (S.gen β ^ n))))
    rw [β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.component_divisor i + E i)) ∧ ∀ β ∈ S.filtration_data_of_injective_cast,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.adj_100 β).2.val (q (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => Place_1.has_value_at_add _ hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.adjoint_mem_iff.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.monodromy_comparison_condition => (γ.2.place_val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, Place_1.exists_integral_fraction_of_valuation_le_one _ hC c (reg h.1 β hβ),
          Place_1.exists_integral_fraction_of_valuation_le_one _ hC c (reg h.1 _ (S.adjoint_mem_iff.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end w_arith.IntermediateFieldIndependence_2.Local_1
