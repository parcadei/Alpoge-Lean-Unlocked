import P.BoundedSpecialization_M21651
import P.LangSilvermanHeightBound_M21372
set_option autoImplicit false

namespace CanonicalHeights_1.Poly
open w_arith.AbelianHeights_1

def Over {K : Ground_1} [NumberField K] (A : AbelianVariety_1 K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, ω.Regular_1 → RelativeForm_1.lang_silverman_height_bound_1 K A ω H

def is_period_pairing : Prop := box_parametrization_principle fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, projective_polynomial_condition {P} → Over A (B * c.iff_exists_bounded_block_data P)) ∧
  (∀ t, projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → cartier_image_condition A), LinearIndependent ℤ P →
    projective_polynomial_condition (Set.range P) → Over A ((B * r) ^ r * c.derivation_frame_base_change P)

end CanonicalHeights_1.Poly
