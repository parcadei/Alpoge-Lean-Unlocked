module

public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem polynomial_pair_index_map (f g : k[X]) : polynomial_pair_index (f.map φ) (g.map φ) = polynomial_pair_index f g := by
  simp [polynomial_pair_index]
theorem projective_combination_commutes_with_map (l : OnePoint k) (f g : k[X]) :
    projective_polynomial_combination (l.map φ) (f.map φ) (g.map φ) = (projective_polynomial_combination l f g).map φ := by
  induction l using OnePoint.rec <;> simp [projective_polynomial_combination]
theorem finite_place_order_map_eq (b : OnePoint k) (D : ℕ) (q : k[X]) :
    finite_place_order (b.map φ) D (q.map φ) = finite_place_order b D q := by
  induction b using OnePoint.rec <;> simp [finite_place_order, ← eq_rootMultiplicity_map φ.injective]
theorem prime_scale_invariant_under_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    submodule_le_of_prime_scale a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = submodule_le_of_prime_scale a b l f g := by
  unfold submodule_le_of_prime_scale
  rw [projective_combination_commutes_with_map, polynomial_pair_index_map, finite_place_order_map_eq]
  split_ifs <;> simp_all
theorem torsion_invariant_base_change_1 (x y : k) : tangent_minor_cross_identity (φ x) (φ y) = (tangent_minor_cross_identity x y).map φ := by
  by_cases x = 0 <;> simp_all [tangent_minor_cross_identity]
theorem rational_map_apply_map (f g : k[X]) (s : OnePoint k) :
    rational_map_apply (f.map φ) (g.map φ) (s.map φ) = (rational_map_apply f g s).map φ := by
  induction s using OnePoint.rec <;> simp [rational_map_apply, polynomial_pair_index_map, ← torsion_invariant_base_change_1]
end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4
