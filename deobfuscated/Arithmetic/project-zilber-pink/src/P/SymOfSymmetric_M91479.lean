import Mathlib
import P.ContainsSpecialLinear_M76433
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem sym_apply_comm {G : ℕ} (v : invariant_forms_submodule G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem sym_of_symmetric {G : ℕ} {τ : WittCoordinateLift G} (h : τ.IsSymm) : sym (scalar_tower_polynomial_comparison τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, scalar_tower_polynomial_comparison]
  · simp only [sym, of_apply, dif_neg e, scalar_tower_polynomial_comparison, h.apply]
theorem comparison_sym {G : ℕ} (v : invariant_forms_submodule G) : scalar_tower_polynomial_comparison (sym v) = v := funext fun p => by simp only [scalar_tower_polynomial_comparison, sym, of_apply, dif_pos p.2]
theorem sym_add_smul_1 {G : ℕ} (v z : invariant_forms_submodule G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
