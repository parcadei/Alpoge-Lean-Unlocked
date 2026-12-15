import P.LieWordFunctional_M04392

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.analytic_germ_over
open Filter Set MvPolynomial Ana_100.A Matrix
section differential_membership_iff
variable {ι κ M : Type}
abbrev BoundedLatticePairs (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def compare_compatible_matrix_images {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : BoundedLatticePairs κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def dot_singleton_coordinate [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def sum_nat_abs_coeff_le [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def is_dependent_over_set (p : Ideal (PadicComplexValuation ι)) : Prop := (range fun τ => transport_ideal τ p).Finite
def RationalAutomorphismLevel (s : κ → PadicComplexValuation ι) : Prop := ∀ τ, exists_ring_maps_with_nilpotent_images τ s = s
def mem_of_iterate_smul_relation (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : ProductFieldAutomorphism, τ ∘ y ∈ S}
def PositiveTraceInvolution (A : ConjugateIntegralOrder) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : ProductFieldAutomorphism), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def FilteredRationalSection [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * sum_nat_abs_coeff_le b ≤ q ∧ ∀ x ∈ S, q * dot_singleton_coordinate a (m x) = dot_singleton_coordinate b (m x)
end differential_membership_iff

def lattice_pair_integral_polynomial_condition_1 : Prop := ∀ (A : AutomorphismHeightMeasure) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), dot_singleton_coordinate a m ≠ 0 → (∀ T q, FilteredRationalSection univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * dot_singleton_coordinate a m = dot_singleton_coordinate b m → A.h ![1, z] ≤ A.h m + (sum_nat_abs_coeff_le a + sum_nat_abs_coeff_le b)
def lattice_pair_integral_polynomial_condition : Prop := ∀ (A : AutomorphismHeightMeasure) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (compare_compatible_matrix_images s y : BoundedLatticePairs κ ι e c → ℂ) ≠ 0 ∧
  A.h (compare_compatible_matrix_images s y : BoundedLatticePairs κ ι e c → ℂ) = e * A.h s + c * A.h (ev (vanishing_of_homogeneous_saturation ι) y)

def valuation_extension_hypothesis_5 : Prop := (∀ a : ℂ, (∀ τ : ProductFieldAutomorphism, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : ProductFieldAutomorphism => τ a).Finite ↔ IsAlgebraic ℚ a
def integral_form_condition : Prop := ∃ A, PositiveTraceInvolution A
def signed_level_compact_cover_criterion : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (PadicComplexValuation ι), p.IsPrime ∧ is_dependent_over_set p ∧ ∃ᶠ x in gen p, x ∈ mem_of_iterate_smul_relation {y}
def theta_valuation_condition : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : ProductFieldAutomorphism, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def homogeneous_gluing_base_change {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def integral_polynomial_condition_15 : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * homogeneous_gluing_base_change w ≤ q ∧
  homogeneous_gluing_base_change w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def hypersurface_size_condition : Prop := ∀ (A : AutomorphismHeightMeasure) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : ProductFieldAutomorphism, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def integral_polynomial_bound_10 : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)) (s : Fin (r + 1) → Fin 2 → PadicComplexValuation ι) A (Λ : ℕ), RelationTerm p r → PositiveTraceInvolution A → is_dependent_over_set p → (∀ i, RationalAutomorphismLevel (s i) ∧ s i 1 ∉ p) →
  (ContainsSpecialLinear_1 p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : BoundedLatticePairs (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => compare_compatible_matrix_images (fun k => ∏ i, ev (s i) y (k i)) y
      FilteredRationalSection (period_solution_locus p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ period_solution_locus p, dot_singleton_coordinate a (m y) ≠ 0
def integral_polynomial_relation_10 : Prop := uniform_analytic_principle fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) (u v : ℕ), is_dependent_over_set p → RationalAutomorphismLevel s → Sub (map_aeval_eq_zero_of_ker_le p (vanishing_of_homogeneous_saturation ι) ^ v) (map_aeval_eq_zero_of_ker_le p s ^ u) → ∃ c, ∀ j i, ∃ a b : BoundedLatticePairs κ ι (u * j) c → ℤ,
  (∀ y ∈ period_solution_locus p, y i ^ (v * j) * dot_singleton_coordinate a (compare_compatible_matrix_images (ev s y) y) = dot_singleton_coordinate b (compare_compatible_matrix_images (ev s y) y)) ∧ ∃ y ∈ period_solution_locus p, dot_singleton_coordinate a (compare_compatible_matrix_images (ev s y) y) ≠ 0

end estimate_le_of_index_le.analytic_germ_over
