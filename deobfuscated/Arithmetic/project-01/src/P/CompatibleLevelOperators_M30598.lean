import P.NaturalScalarFamilyCondition_M50520

set_option autoImplicit false
noncomputable section
namespace Ana_100.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open DynamicalSetting_1
def admissible_support_index {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def mem_weight_subgroup_of_block_diagonal {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : ProjectiveEndomorphismData ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous_1 θ B)
def exists_kernel_vector_or_bounded_multiplier : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def quadratic_coordinate_condition (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := admissible_support_index q ∧ (∀ j, admissible_support_index (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (transfer_invariant_valuation_predicate θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, mem_weight_subgroup_of_block_diagonal q (H.φ v) = D * mem_weight_subgroup_of_block_diagonal q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < mem_weight_subgroup_of_block_diagonal (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def norm_bound_operator_action (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def abs_val_form_le (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • norm_bound_operator_action H z, c 1 • norm_bound_operator_action H z', c 2 • norm_bound_operator_action H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, norm_bound_operator_action H z ≠ 0 ∧ (∀ z' (c : ℂ), norm_bound_operator_action H z' = c • norm_bound_operator_action H z → z' - z ∈ exists_kernel_vector_or_bounded_multiplier H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, quadratic_coordinate_condition H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![norm_bound_operator_action H z, fderiv ℂ (norm_bound_operator_action H) z v]) 
def CompatibleLevelOperators : Prop := ∀ τ : ProductFieldAutomorphism, ∃ (θ' : ProjectiveEndomorphismData ℂ M D) (H' : Homogeneous_1 θ' ((τ ∘ ·) '' B)), θ'.F = exists_ring_maps_with_nilpotent_images τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def hypersurface_coefficient_family (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def homogeneous_family_principle (P : ∀ {M D : ℕ} {θ : ProjectiveEndomorphismData ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, Homogeneous_1 θ B → Prop) : Prop :=
  ∀ M D (θ : ProjectiveEndomorphismData ℂ M D) B (H : Homogeneous_1 θ B), 2 ≤ D → P H
def EvenAutomorphicFunctionConditions {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def lattice_affine_shift_membership_iff : Prop := ∀ g b β, ∀ η ∈ EvenAutomorphicFunctionConditions (g := g) b β, η ≠ 0 → ∃ q, admissible_support_index q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal q v) ∧
  ∀ v, mem_weight_subgroup_of_block_diagonal q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ EvenAutomorphicFunctionConditions b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def even_theta_compatibility : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ EvenAutomorphicFunctionConditions b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def exists_quadratic_coordinate_data : Prop := homogeneous_family_principle fun H => ∃ q κ, quadratic_coordinate_condition H q κ
def weierstrass_rational_function_3 : Prop := homogeneous_family_principle fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), ProperIntegralVariety (hypersurface_coefficient_family ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (hypersurface_coefficient_family ((H.Φ <| p₀ + ·) '' L))
def lattice_exponential_torsion_criterion : Prop := homogeneous_family_principle fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, admissible_support_index (fun z => (α z j).re) ∧ admissible_support_index fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ exists_kernel_vector_or_bounded_multiplier H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.card_le_degree_pow ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ exists_kernel_vector_or_bounded_multiplier H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def theta_valuation_condition : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def differential_continuity_condition_35 : Prop := homogeneous_family_principle fun {_ _ θ _} H => ∀ S, H.Torsion_1 S → point_set_relation θ.card_le_degree_pow S
def differentiability_continuity_condition : Prop := ∀ (A : ConjugateIntegralOrder) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → PadicComplexValuation ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def differential_continuity_condition_36 : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → Closed_1 Set.univ E)
def smooth_continuity_condition_3 : Prop := homogeneous_family_principle fun {M D θ B} H => Std H → ∀ (τ : ProductFieldAutomorphism) (θ' : ProjectiveEndomorphismData ℂ M D) (H' : Homogeneous_1 θ' ((τ ∘ ·) '' B)), θ'.F = exists_ring_maps_with_nilpotent_images τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, abs_val_form_le H' o = (fun x i => τ ∘ x i) '' abs_val_form_le H 0
def continuous_differential_condition_3 : Prop := homogeneous_family_principle fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def differentiable_continuity_condition_2 : Prop := ∀ (A : ConjugateIntegralOrder) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (PadicComplexValuation (κ ⊕ κ'))) (J' : Ideal (PadicComplexValuation κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ period_solution_locus J → Sum.elim (c • x) (c' • y) ∈ period_solution_locus J) → (∀ x ∉ period_solution_locus J', ∀ k, {y | Sum.elim x y ∈ period_solution_locus J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ period_solution_locus J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ period_solution_locus J → A.h y ≤ c * A.h x + c
def differential_continuity_condition : Prop := homogeneous_family_principle fun {_ _ θ _} H => Std H → CompatibleLevelOperators H → ∀ A V, ProperIntegralVariety V → V ⊆ hypersurface_coefficient_family (Set.range (norm_bound_operator_action H)) → projective_order_condition A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ exists_kernel_vector_or_bounded_multiplier H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ exists_kernel_vector_or_bounded_multiplier H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • norm_bound_operator_action H (z₀ + v)}
def mul_vec_preimage_with_coefficients_in_set : Prop := homogeneous_family_principle fun {M _ θ _} H => Std H → CompatibleLevelOperators H → ∀ (A : ConjugateIntegralOrder) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ hypersurface_coefficient_family (Set.range (norm_bound_operator_action H)), eval x P = 0) → aeval a P = 0) → NaturalScalarFamilyCondition (ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ fun o : Option (Fin (M + 1)) => o.elim c a), transfer_derivation_bounds A (common_zero_iff_of_span_eq θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def intertwining_condition : Prop := homogeneous_family_principle fun {_ _ θ B} H => Std H → CompatibleLevelOperators H → ∀ A S, ProperIntegralVariety S → S ⊆ B → (∃ p, H.Φ p ∈ S) → projective_order_condition A θ S → H.Torsion_1 S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ exists_kernel_vector_or_bounded_multiplier H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end Ana_100.A
