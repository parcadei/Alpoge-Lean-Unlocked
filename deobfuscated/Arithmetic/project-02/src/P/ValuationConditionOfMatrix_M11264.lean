import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342
import P.ExistsCountableCompatibleExtension_M20955
import P.FinitePlacesBound_M13942

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem valuation_condition_of_matrix : hypersurface_chart_condition := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB hg X b S M hM
  have hC := hK.has_100
  choose T h_mem_2282 hTcard using fun i =>
    (S.unmarked_fiber_infinite hC.algebraic_field_condition_1 i).exists_subset_card_eq (2 * S.d i + 1).toNat
  have hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.monodromy_comparison_condition) ∉ S.filtration_data_of_injective_cast := fun i P hP => h_mem_2282 i hP
  have hcard : ∀ i, 2 * S.d i < (T i).card := by
    intro i
    rw [hTcard i]
    have := Int.self_le_toNat (2 * S.d i + 1)
    omega
  set B : Finset S.monodromy_comparison_condition := Finset.univ.sigma T with h_arg_4920
  choose y hy using hM.exists_strip_exp_power
  have commuting_matrix_polynomial_relation : ∀ β ∈ B, M.sp (y β) = β := by
    intro β hβ
    have hn : β ∉ S.filtration_data_of_injective_cast := hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
    rcases hy β with h | h
    · exact h
    · rw [h, S.not_mem_iff_fixed.mp hn]
  have hinj : ∀ β ∈ B, ∀ β' ∈ B, y β = y β' → β = β' := by
    intro β hβ β' hβ' h
    rw [← commuting_matrix_polynomial_relation β hβ, ← commuting_matrix_polynomial_relation β' hβ', h]
  refine ⟨B.image y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
    rw [commuting_matrix_polynomial_relation β hβ]
    exact hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
  · intro x hx x' hx' hxx'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    rw [commuting_matrix_polynomial_relation β hβ, commuting_matrix_polynomial_relation β' hβ'] at hxx'
    rw [hxx']
  · intro ψ hψ
    have hreg : ∀ (q : X.R 2 0) β, (y β).finrank_le_sum_local_contributions 0 (q.1 * M.gen X β ^ 2) := fun q β =>
      FieldPointFunctor.local_bound_of_over hK hB X b hM.pre q.2 (hy β)
    let e := B.equivFin
    let ev : X.R 2 0 →ₗ[Ω] Fin B.card → Ω :=
      { toFun := fun q k => (y (e.symm k).1).val (q.1 * M.gen X (e.symm k).1 ^ 2)
        map_add' := fun q q' => by
          funext k
          simp only [Submodule.coe_add, add_mul, Pi.add_apply]
          exact (y _).has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hreg q _) (hreg q' _)
        map_smul' := fun a q => by
          funext k
          simp only [Submodule.coe_smul, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact (y _).exists_integral_fraction_of_valuation_le_one hC a (hreg q _) }
    have hbound : ∀ q, b.1 (ψ q) ≤ FieldPointFunctor.valued_linear_size b.1 (ev q) := by
      intro q
      refine (hψ q).trans ((FieldPointFunctor.finite_places_bound hK hB hg X b hM T hT hcard y commuting_matrix_polynomial_relation q.2).trans ?_)
      refine Finset.sup_le fun β hβ => ?_
      have := Finset.le_sup (f := fun k => b.1 (ev q k)) (Finset.mem_univ (e ⟨β, hβ⟩))
      simpa [ev, e, FieldPointFunctor.valued_linear_size] using this
    obtain ⟨c, hc1, nor_101⟩ := FieldPointFunctor.exists_countable_compatible_extension b.1 (hK.valuation_group_data.norm Ω _ _ b.1) ev ψ hbound
    refine ⟨fun x => if h : M.sp x ∈ B then c (e ⟨M.sp x, h⟩) else 0, fun x => ?_, fun q => ?_⟩
    · dsimp only
      split_ifs
      · exact hc1 _
      · simp
    · rw [nor_101 q, Finset.sum_image hinj, ← Finset.sum_coe_sort B, ← e.sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h := commuting_matrix_polynomial_relation β.1 β.2
      simp [ev, h]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
