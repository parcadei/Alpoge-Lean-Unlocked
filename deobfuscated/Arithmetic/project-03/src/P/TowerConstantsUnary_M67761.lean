import P.CoreDimensionBound_M70493
import P.LargeDegreePowerBounds_M07811

namespace NumberFieldEmbeddings_1

private theorem tower_constants_unary : Tow_100 id 4 core_dimension_bound :=
  have h : Tow_100 id 0 fun g : ℕ => g := .exists_valuation_adapted_coordinates .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem tower_constants_sum :
    Tow_100 (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => core_dimension_bound_1 x.1 x.2.1 x.2.2 :=
  .mul (.exists_valuation_adapted_coordinates (ind_102.val_166.exists_level_three_translate .snd) fun _ => by omega) (.exists_valuation_adapted_coordinates (ind_102.val_166.snd .snd) fun _ => by omega)

theorem computable_auxiliary_bounds_2 : Computable core_dimension_bound ∧ (Computable fun x : ℕ × ℕ × ℕ => core_dimension_bound_1 x.1 x.2.1 x.2.2) ∧
    Computable genus_bound_3 ∧ Computable₂ core_height_bound :=
  ⟨tower_constants_unary.1, tower_constants_sum.1, tower_constants_identity.1, tower_constants_pair_sum.1⟩

theorem exists_ackermann_bounds {r : ℕ} (hr : 5 ≤ r) : (∀ g, core_dimension_bound g ≤ ack r (g + 5)) ∧
    (∀ g N k, core_dimension_bound_1 g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, genus_bound_3 g ≤ ack r (g + 5)) ∧
    ∀ g M, core_height_bound g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (tower_constants_unary.tower_constants_le_ack (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (tower_constants_sum.tower_constants_le_ack (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (tower_constants_identity.tower_constants_le_ack (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (tower_constants_pair_sum.tower_constants_le_ack (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end NumberFieldEmbeddings_1
