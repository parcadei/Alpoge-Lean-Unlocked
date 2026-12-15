module

public import P.UniformTestBounds_M18542

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def bounded_aeval_of_common_denominator (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem mem_iff_eval_unit_mem {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.bounded_aeval_of_common_denominator := Iff.rfl
theorem complexity_bound_mono (h : U ≤ V) : U.bounded_aeval_of_common_denominator ≤ V.bounded_aeval_of_common_denominator := fun _ hw => h hw
theorem le_of_test_set_subset (h : ∀ w ∈ U.bounded_aeval_of_common_denominator, w ∈ V.bounded_aeval_of_common_denominator) : U ≤ V := fun x hx => h (x ()) hx
theorem mem_inf_iff_2 : w ∈ (U ⊓ V).bounded_aeval_of_common_denominator ↔ w ∈ U.bounded_aeval_of_common_denominator ∧ w ∈ V.bounded_aeval_of_common_denominator := Iff.rfl
theorem exists_add_bounded_eval : w ∈ (U ⊔ V).bounded_aeval_of_common_denominator ↔ ∃ a ∈ U.bounded_aeval_of_common_denominator, ∃ b ∈ V.bounded_aeval_of_common_denominator, a + b = w :=
  mem_adjoin_inv_iff_mul_pow_mem.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem sub_mem_bounded_aeval : w ∈ (U ⊔ V).bounded_aeval_of_common_denominator ↔ ∃ a ∈ U.bounded_aeval_of_common_denominator, w - a ∈ V.bounded_aeval_of_common_denominator :=
  exists_add_bounded_eval.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem mem_top_evaluation (w : M.W) : w ∈ (⊤ : M.Sub Unit).bounded_aeval_of_common_denominator := trivial
theorem mem_bot_iff_eq_zero_1 : w ∈ (⊥ : M.Sub Unit).bounded_aeval_of_common_denominator ↔ w = 0 :=
  mem_bot_of_empty_variables.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem mem_image_iff_exists_action {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).bounded_aeval_of_common_denominator ↔ ∃ x ∈ A.1, arithmeticAction_1 M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem image_membership_criterion {f : M.admissible_endomorphisms} : w ∈ (U.transform_submodule f).bounded_aeval_of_common_denominator ↔ ∃ v ∈ U.bounded_aeval_of_common_denominator, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, wed_100, e⟩ => ⟨fun _ => v, wed_100, funext fun _ => e⟩⟩
theorem mem_comap_iff_apply_mem {f : M.admissible_endomorphisms} : w ∈ (U.transform_submodule_2 f).bounded_aeval_of_common_denominator ↔ f.1 w ∈ U.bounded_aeval_of_common_denominator := Iff.rfl
end Sub
end int_102

end Ari_102
