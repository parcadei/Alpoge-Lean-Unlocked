import P.UniformBoundOnCompactFlats_M52092

namespace NumberFieldEmbeddings_1

open Eff_100

theorem field_coordinate_relations_of_computable {β : ℕ → ℕ} (frames : complex_uniformization_condition) (h : lattice_matrix_number_field_condition β) : field_coordinate_relations β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.uniform_bound_on_compact_flats hχ hE (Nat.factorial_ne_zero _) inv

end NumberFieldEmbeddings_1
