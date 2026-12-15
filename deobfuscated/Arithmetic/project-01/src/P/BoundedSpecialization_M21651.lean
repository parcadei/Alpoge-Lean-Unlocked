import P.DerivationFrameBaseChange_M19365
set_option autoImplicit false

namespace CanonicalHeights_1.Poly
open Module w_arith.AbelianHeights_1

def box_parametrization_principle (T : ∀ {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ}, ProjectiveCoordinateCover A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (m : ℕ) (c : ProjectiveCoordinateCover A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def base_change_lang_silverman_height_condition : Prop := box_parametrization_principle fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, projective_polynomial_condition {P} → rooted_direction_relation A (B * c.iff_exists_bounded_block_data P)

def lang_silverman_conjecture_1 : Prop := box_parametrization_principle fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} → rooted_direction_relation A (B * t)

def BoundedSpecialization : Prop := box_parametrization_principle fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.iff_exists_bounded_block_data P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (cartier_image_condition A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.iff_exists_bounded_block_data P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def uniform_lang_silverman : Prop := box_parametrization_principle fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → cartier_image_condition A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.derivation_frame_base_change P ∧ (A.dim ≠ 0 → projective_polynomial_condition (Set.range P) → rooted_direction_relation A ((B * r) ^ r * c.derivation_frame_base_change P))

end CanonicalHeights_1.Poly
