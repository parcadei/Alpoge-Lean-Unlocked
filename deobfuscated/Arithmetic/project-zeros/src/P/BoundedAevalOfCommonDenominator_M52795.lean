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

private theorem mem_underlying_iff_const_mem : w ∈ U.bounded_aeval_of_common_denominator ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem mem_iff_eval_unit_mem {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.bounded_aeval_of_common_denominator := Iff.rfl

theorem complexity_bound_mono (h : U ≤ V) : U.bounded_aeval_of_common_denominator ≤ V.bounded_aeval_of_common_denominator := fun _ hw => Sub.le_iff_pointwise.mp h hw

theorem le_of_test_set_subset (h : ∀ w ∈ U.bounded_aeval_of_common_denominator, w ∈ V.bounded_aeval_of_common_denominator) : U ≤ V :=
  Sub.le_iff_pointwise.mpr fun _ hx => mem_iff_eval_unit_mem.mpr (h _ (mem_iff_eval_unit_mem.mp hx))

theorem mem_inf_iff_2 : w ∈ (U ⊓ V).bounded_aeval_of_common_denominator ↔ w ∈ U.bounded_aeval_of_common_denominator ∧ w ∈ V.bounded_aeval_of_common_denominator := by
  rw [mem_underlying_iff_const_mem, Sub.inf_val, Submodule.mem_inf]; rfl

theorem exists_add_bounded_eval : w ∈ (U ⊔ V).bounded_aeval_of_common_denominator ↔ ∃ a ∈ U.bounded_aeval_of_common_denominator, ∃ b ∈ V.bounded_aeval_of_common_denominator, a + b = w := by
  rw [mem_underlying_iff_const_mem, Sub.val_sup_1, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem sub_mem_bounded_aeval : w ∈ (U ⊔ V).bounded_aeval_of_common_denominator ↔ ∃ a ∈ U.bounded_aeval_of_common_denominator, w - a ∈ V.bounded_aeval_of_common_denominator := by
  simp [exists_add_bounded_eval, ← eq_sub_iff_add_eq']

theorem mem_top_evaluation (w : M.W) : w ∈ (⊤ : M.Sub Unit).bounded_aeval_of_common_denominator := by
  simp [mem_underlying_iff_const_mem]

theorem mem_bot_iff_eq_zero_1 : w ∈ (⊥ : M.Sub Unit).bounded_aeval_of_common_denominator ↔ w = 0 := by
  simp [mem_underlying_iff_const_mem, funext_iff]

theorem mem_image_iff_exists_action {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).bounded_aeval_of_common_denominator ↔ ∃ x ∈ A.1, arithmeticAction_1 M.W t x () = w := by
  simp [mem_underlying_iff_const_mem, funext_iff, Unique.forall_iff]

theorem image_membership_criterion {f : M.admissible_endomorphisms} : w ∈ (U.transform_submodule f).bounded_aeval_of_common_denominator ↔ ∃ v ∈ U.bounded_aeval_of_common_denominator, f.1 v = w := by
  rw [mem_underlying_iff_const_mem, Sub.mem_transform_submodule_iff]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, wed_100, e⟩ => ⟨_, wed_100, funext fun _ => e⟩⟩

theorem mem_comap_iff_apply_mem {f : M.admissible_endomorphisms} : w ∈ (U.transform_submodule_2 f).bounded_aeval_of_common_denominator ↔ f.1 w ∈ U.bounded_aeval_of_common_denominator := Iff.rfl
end Sub
end int_102

end Ari_102
