import P.PolynomialAtlasHypotheses_M38138
import P.EventualResidueModel_M46456
import P.ExistsUniformTraceBound_M21260

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale subspace_distance_3)
open Ari_102.Pri_101.prime_power_bound_condition (ModularDivisibilityData LocalMatrixApproximation HomogeneousEliminationData dist_le_of_observable_family_close PolynomialProjectionFamily transform_germ_unique exists_field_extension_of_integral exists_bounded_eliminant_of_invariant_family abs_rel_eval_sub_bound exists_scaled_affine_parameters eventually_matrix_bounds_of_witt_units relation_term_divisibility_bound matrix_list_prod_bound list_prod_bound_map
  one_le_list_prod_bound)

structure PrimeResiduePrinciples : Prop where
  eval_prime_model : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ →
      (RationalUltrascale.M dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.M P
  eval_polynomial_atlas : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (RationalUltrascale.Pol_101 dep s (V := ι → ZMod (p ^ n))).eval (independent_residue_weight ζ E σ) = d.exists_iterate_stable_prime_subset.Pol_101 P
  eva_107 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (RationalUltrascale.S dep s (.t z T θ)).eval (independent_residue_weight ζ E σ) =
        d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y (fun β => ((z β.1.1).val : ℤ)) (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0
          ((exists_field_extension_of_integral dep T).card * P.A - θ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P
  eval_weighted_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ} {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)}
    (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {σ : ℝ} {s : RationalUltrascale} {P : HomogeneousEliminationData}, Nonempty (FilteredNilpotentGenerators dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (RationalUltrascale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (independent_residue_weight ζ E σ) =
        d.exists_iterate_stable_prime_subset.M P ⊓ d.exists_iterate_stable_prime_subset.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.exists_iterate_stable_prime_subset.Pol_101 P
  elimination_submodule_eq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      Pri_101.PolynomialElimination_2.weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pri_101.PolynomialElimination_2.integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) w θ =
        Pri_101.PolynomialElimination_2.weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (Pri_101.PolynomialElimination_2.integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ : ℝ}
  {E : NormalizedWeightCoordinates dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)} (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) {P : HomogeneousEliminationData}

variable (ok : P.AffineRelationSystem (transform_germ_unique dep) κ) (h_loc_11894 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : dist_le_of_observable_family_close d.exists_iterate_stable_prime_subset P D}
  (h : PolynomialProjectionFamily p (dep := dep) m.a.T D P.N)
abbrev local_matrix_approximation : LocalMatrixApproximation dep := ⟨p, W.M, κ, d.exists_iterate_stable_prime_subset, P, ok, D, m, h_loc_11894, h⟩

end Prime

end w_arith.G
