module

public import P.InfinitePlaceWeightComparison_M75410

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

def exists_character_of_lie_compatibility {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def transition_weight {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 :=
  if j = o then i else if j < o then 1 else 0

def indexed_coordinate_pair_weight {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 :=
  exists_character_of_lie_compatibility (o p.1) (t p.1) p.2

namespace UltrafilterScale
variable (R : UltrafilterScale)

def projective_point_field_condition (Y : prime_residue_family) : Prop := ∀ ε > 0, R.rooted_direction_relation Y fun i => Real.exp (ε * R.J i)

end UltrafilterScale

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)

def residue_family_point (o : Fin R.n) (t : ℝ≥0) (Z : prime_residue_family) : W.X :=
  W.K (fun _ : Unit => Z) fun p => exists_character_of_lie_compatibility o t p.2

def RationalUltrascale : Prop := ∀ (u u' : ℕ → ℕ) (ξ coordinate_values : ℝ≥0) (x z : W.X), (PadicComplexValuation.inf u).AffineRelationSystem R → (PadicComplexValuation.inf u').AffineRelationSystem R →
  ξ * (PadicComplexValuation.inf u).depth R = coordinate_values * (PadicComplexValuation.inf u').depth R →
  (PadicComplexValuation.inf u).depth R * W.modular_matrix_entry _ x (W.ν (.inf u) (ξ • z)) =
    (PadicComplexValuation.inf u').depth R * W.modular_matrix_entry _ x (W.ν (.inf u') (coordinate_values • z))

def Top (𝔭 : PadicComplexValuation) (w : W.X) : Prop := ∀ x, W.modular_matrix_entry 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def InvariantOrthogonalityConditions (𝔭 : PadicComplexValuation) (w Θ : W.X) : Prop :=
  ∀ x, W.modular_matrix_entry 𝔭 x (W.ν 𝔭 w) + matrix_family_bilinear_form x Θ ≤ W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end EquivariantCone
end Ari_102.number_field_zeta_condition
