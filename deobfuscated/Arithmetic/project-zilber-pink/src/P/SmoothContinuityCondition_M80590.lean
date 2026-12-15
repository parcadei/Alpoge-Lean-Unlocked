import P.MRingComplexityFiltration_M47911

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation NormedSpace

def continuous_independence_condition_1 : Prop := (∀ (n : ℕ) (A : transform_compatible n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (complex_coordinate_condition n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : IsHypersurfacePresentation, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (block_mem_lie_algebra_iff Z)
def LT : Prop := ∀ (D : IsHypersurfacePresentation) (S : Submodule ℝ (complex_coordinate_condition D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, exists_integral_commutator_expansion D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : complex_coordinate_condition D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def continuous_independence_condition : Prop := analytic_matrix_condition_17 → zilber_pink_height_bound_13 → theta_locus_cardinality_criterion → continuous_independence_condition_1 → LT
def valuation_tuple_number_field_condition : Prop := ∀ (D : IsHypersurfacePresentation), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.exists_exponential_summability x *ᵥ v
def smooth_continuity_condition_2 : Prop := ∀ (n r : ℕ) (V : ℕ → RootCorootAxioms n) (S : ℕ → complex_coordinate_condition n ℝ) (O : ℕ → Set (complex_coordinate_condition n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ derivation_residue_set (V (i + 1)) ∧ S i ∉ derivation_residue_set (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → complex_coordinate_condition n ℤ) (k : Fin m → ℕ) (c : Fin m → complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ derivation_residue_set (V (k j)), c j v = 0) ∧ ∀ v ∈ derivation_residue_set (V r), v = ∑ j, c j v • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j))

end finite_scale_index.N
