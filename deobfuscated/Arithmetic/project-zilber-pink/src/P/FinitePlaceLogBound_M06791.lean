module
public import P.PrimePowerResidueConditionMono_M68442
public import P.PrimeWeightScaleBound_M99648
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace PrimeDistribution_7

def fin_two_equiv_sum_unit : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem finite_place_log_bound (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {V : Fin 2 → characteristic_locus → ℤ}
    {q finite_place_sum : ℕ} [NeZero q] (hR : galois_congruence_condition ω S n V q finite_place_sum) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    parameter_pair_condition_1 w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_le_7967⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_loc_22808, h_le_7296, hΛ⟩ := id hreg
  have eva_108 : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := eva_108
  have h_le_4160 : finite_place_sum ≠ 0 := by
    rintro rfl
    exact (h_le_7967 P₀ hP₀).1 (dvd_zero _)
  have h_loc_24741 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have h_loc_8043 : Loc (V 1) := by
    have hL := ((h_loc_24741.prime_power_lift_condition_reindex g).exi_114 h_loc_24741).comp fun p : ℤ × ℤ => (p.1 - p.2) / (finite_place_sum : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, exi_114] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_le_4160)]
  have h_mem_621 : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, nonnegative_function_family_bound n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have noe_100 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact h_mem_621 m μ
  have hst : prime_family_estimate ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, noe_100⟩, by norm_num <;> linarith, hn⟩
  have twisted_real_part_cosine_bound := FlatUltrafilterModel.prime_weight_estimate_1.exists_integral_reindexing hst h fin_two_equiv_sum_unit
  have extended_function_family : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ fin_two_equiv_sum_unit.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have h_loc_8305 : V ∘ fin_two_equiv_sum_unit.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [extended_function_family, h_loc_8305] at twisted_real_part_cosine_bound
  have h_loc_7251 : ∀ P ∈ ω.S, ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 (local_component_lifting S) E V ∧ Indep (E 1) (exi_114 (V 0) (E 0)) :=
    fun P hP => (h_le_7967 P hP).2
  have h_loc_18213 : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → characteristic_locus → ZMod m}, (siegel_uniformization_1 fun o α => E α o) →
      siegel_uniformization_1 (E 0) ∧ siegel_uniformization_1 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (uniform_fibers_of_equiv (piFinTwoEquiv fun _ => ZMod m))
    have h2 : siegel_uniformization_1 (exi_114 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(uniform_pair_iff.1 h2).1, (uniform_pair_iff.1 h2).2.1⟩
  have bounded_field_representation_one : ∀ {m : ℕ} [NeZero m] {Z : characteristic_locus → ZMod m}, siegel_uniformization_1 Z → siegel_uniformization_1 fun o (_ : Unit) => Z o := by
    intro m _ Z int_109
    exact int_109.comp (uniform_fibers_of_equiv (Equiv.funUnique Unit (ZMod m)).symm)
  have h_le_3987 : SublatticeShiftAndTailConditions ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [h_loc_24741, h_loc_8043], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_loc_7251 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, h_mem_621 m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (uniform_fibers_of_equiv (fin_two_equiv_sum_unit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : SublatticeShiftAndTailConditions ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => h_loc_24741, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_loc_7251 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, bounded_field_representation_one (h_loc_18213 hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)) (E' : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)),
      prime_power_residue_condition_1 (local_component_lifting S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (exi_114 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := h_loc_7251 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (uniform_fibers_of_equiv (fin_two_equiv_sum_unit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (observable_relation_comp_1 (E 1) fun x _ => x)
        (observable_relation_comp_1 (exi_114 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have h_loc_14014 := FlatUltrafilterModel.prime_weight_estimate_1.drop hreg h_le_3987 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) twisted_real_part_cosine_bound
  have hX : siegel_uniformization_1 fun o (_ : Unit) => U o := bounded_field_representation_one hU
  have h_loc_158 : (fun _ : Unit => V 0) = fun α : Unit => exists_uniform_adjoint_residual_bound ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [h_loc_158] at h_loc_14014
  have h_loc_12910 : prime_family_estimate ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact FlatUltrafilterModel.coordinate_extension_uniformization h_loc_12910 hX h_loc_14014

end PrimeDistribution_7
end com_125
