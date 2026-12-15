import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open w_arith.V.number_field_polynomial_2

namespace has_bounded_height

theorem derivation_mem_local_ring (h_loc_8440 : absolute_value_integral_condition) {F₀ : Type} [Field F₀] [CharZero F₀] (𝒢 : Germ F₀) {a X L : ℕ}
    (hR : 𝒢.ArithmeticScaleConditions a X L 2) {f : 𝒢.K} (hf : 𝒢.EquivariantDomainMap X L f) (i : Fin 𝒢.s) : 𝒢.D i f ∈ 𝒢.z.A := by
  obtain ⟨-, h_loc_18213, -, -, -, hderiv, -⟩ := h_loc_8440 F₀ 𝒢 a X L
  have hX : 2 ≤ X := hR.2.2.1
  exact (hderiv f (𝒢.D i) hR hf fun k => (h_loc_18213 hX).1.2 i k).1

end has_bounded_height

open has_bounded_height in
theorem bounded_height_of_matrix_data : has_bounded_height := by
  intro h_loc_8440 F₀ F _ _ _ _ 𝒢 𝒢' ε a X L ι g hR hg
  refine ⟨fun l => (ε.val (g l) (hg l).1).2, ?_⟩
  ext i l
  simp only [Germ.exists_complementary_rank_minor, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  rw [(ε.deriv (g l)).1 i]
  exact (ε.val _ (derivation_mem_local_ring h_loc_8440 𝒢 hR (hg l) i)).2

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
