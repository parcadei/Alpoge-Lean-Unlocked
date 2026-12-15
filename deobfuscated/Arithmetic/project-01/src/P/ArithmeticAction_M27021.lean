import Mathlib
set_option autoImplicit false

namespace ValuedFieldExtensions_3.Y
open MvPolynomial
noncomputable section
structure dist_le_of_observable_family_close (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  homogeneous_1 : ∀ i, (G i).IsHomogeneous β
  induced_element_map : ∀ j, (F j).IsHomogeneous δ
namespace dist_le_of_observable_family_close
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : dist_le_of_observable_family_close K M δ β r)
def power_series_evaluation_condition {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def arithmeticAction_1 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def padic_matrix_polynomial_condition (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.power_series_evaluation_condition x → eval x P = 0
structure GeneratedDegreeBound : Prop where
  minimal_relation_of_independent_eval : ∀ P Q, f.padic_matrix_polynomial_condition (P * Q) → f.padic_matrix_polynomial_condition P ∨ f.padic_matrix_polynomial_condition Q
  lin : ∀ P, f.padic_matrix_polynomial_condition P → P.IsHomogeneous 1 → P = 0
  exists_spanning_field_generators : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.padic_matrix_polynomial_condition Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.padic_matrix_polynomial_condition (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.padic_matrix_polynomial_condition (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.power_series_evaluation_condition x → f.power_series_evaluation_condition (f.arithmeticAction_1 x) ∧ (f.arithmeticAction_1 x = 0 → x = 0)
def FilteredMatrixExpansion (u : GL (Fin (M + 1)) K) (g : dist_le_of_observable_family_close K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.power_series_evaluation_condition ((u.1.map (algebraMap K _)).mulVec x) ↔ f.power_series_evaluation_condition x) ∧
    (f.power_series_evaluation_condition x → g.arithmeticAction_1 ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.arithmeticAction_1 x))
variable [NumberField K]
def iff_exists_bounded_block_data (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.arithmeticAction_1^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end dist_le_of_observable_family_close
def valuation_coefficient_bound : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : dist_le_of_observable_family_close K M δ β r),
  f.GeneratedDegreeBound → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : dist_le_of_observable_family_close K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.FilteredMatrixExpansion u g ∧
    H.IsHomogeneous e ∧ ¬ f.padic_matrix_polynomial_condition (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.power_series_evaluation_condition x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.iff_exists_bounded_block_data x

end
end ValuedFieldExtensions_3.Y
