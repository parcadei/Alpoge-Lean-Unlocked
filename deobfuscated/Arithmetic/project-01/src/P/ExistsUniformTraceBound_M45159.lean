import P.HomogeneousEliminationData_M64548
import P.Closed_M31213

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev Equ_100 := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := WittCoordinateLift g × (power_series_order_ideal g → ℝ) × (Fin n → ℂ)
abbrev ConvexCoordinateChart (g M n : ℕ) := (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) ⊕ (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) ⊕ Fin n
def witt_series_eval (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def definable_exists_of_reindexing (M : ℕ) (τ : WittCoordinateLift g) (p : power_series_order_ideal g → ℝ) (c : FiniteRelationWitnesses g M) : ℂ := witt_series_eval τ (fun i => ((c i : ℕ) : ℚ) / M) (eve_101 τ p)
def co (M : ℕ) (x : Y g n) : ConvexCoordinateChart g M n → ℂ
  | .inl c => number_field_evaluation_estimate M x.1 c.1 / number_field_evaluation_estimate M x.1 c.2
  | .inr (.inl c) => definable_exists_of_reindexing M x.1 x.2.1 c.1 / definable_exists_of_reindexing M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def dou_100 (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev is_projective_tensor_power (g M n : ℕ) := FiniteRelationWitnesses g M ⊕ FiniteRelationWitnesses g M ⊕ Fin n
def equivariant_polynomial_condition_1 {M : ℕ} (K : Equ_100) (F : MvPolynomial (is_projective_tensor_power g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def period_solution_locus {M : ℕ} (𝒢 : Set (MvPolynomial (is_projective_tensor_power g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ exi_130 g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (number_field_evaluation_estimate M x.1) (Sum.elim (definable_exists_of_reindexing M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def point_set_condition_1 (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', eve_101 x.1 p' = eve_101 x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure auxiliary_matrix_minor (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (power_series_order_ideal g → ℚ)
  v₀ : power_series_order_ideal g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev auxiliary_matrix_minor.minor_function_space (D : auxiliary_matrix_minor g n) : Submodule ℝ (power_series_order_ideal g → ℝ) := rational_span ℝ (D.B : Set (power_series_order_ideal g → ℚ))
abbrev auxiliary_matrix_minor.complex_span_of_rational_vectors (D : auxiliary_matrix_minor g n) : Submodule ℂ (Fin n → ℂ) := rational_span ℂ (D.L : Set (Fin n → ℚ))
def auxiliary_matrix_minor.AffineRelationSystem (D : auxiliary_matrix_minor g n) : Prop := upper_half_plane_condition_1 D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def auxiliary_matrix_minor.prime_quotient_substitution_relations (D : auxiliary_matrix_minor g n) : Set (Y g n) := {x | x.1 ∈ exists_uniform_specialization_bounds D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.minor_function_space ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.complex_span_of_rational_vectors}
def exists_local_analytic_factorization (x : Y g n) : Set (Y g n) := {x' | ∀ D : auxiliary_matrix_minor g n, D.AffineRelationSystem → x ∈ D.prime_quotient_substitution_relations → x' ∈ D.prime_quotient_substitution_relations}
def auxiliary_matrix_minor.BoundedCoefficientFamily (D : auxiliary_matrix_minor g n) (N : ℕ) : Prop := subalgebra_compatibility (D.𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧
  (∃ P : upper_half_plane_relation g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, exists_derivation_over_algebraic_extension P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, exists_derivation_over_algebraic_extension P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def projective_point_field_condition (x : Y g n) (X : ℝ) : Prop := ∃ (D : auxiliary_matrix_minor g n) (N : ℕ), D.AffineRelationSystem ∧ D.prime_quotient_substitution_relations = exists_local_analytic_factorization x ∧ D.BoundedCoefficientFamily N ∧ (N : ℝ) ≤ X
def auxiliary_matrix_minor.rational_matrix_point_condition (D : auxiliary_matrix_minor g n) (x : Y g n) : Prop := D.AffineRelationSystem ∧ lie_subspace_compatible D.𝔥 x.1 ∧ (∀ b ∈ D.minor_function_space, complex_of_rooted_direction_system x.1 *ᵥ b ∈ D.minor_function_space) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.minor_function_space
def auxiliary_matrix_minor.minor_fiber (D : auxiliary_matrix_minor g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ analytic_sequence_of_auxiliary_hypotheses D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.minor_function_space ∧ x'.2.2 - x.2.2 ∈ D.complex_span_of_rational_vectors}
def exi_114 (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : ConvexCoordinateChart g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ exi_130 g ∧ co M x = ξ
def mul_pair_matrix_eq_mul_single (M : ℕ) (X : ℝ) (ξ coordinate_values : ConvexCoordinateChart g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M coordinate_values x' ∧
  ∃ (D : auxiliary_matrix_minor (g + g) (n + n)) (N : ℕ), D.AffineRelationSystem ∧ D.BoundedCoefficientFamily N ∧ (N : ℝ) ≤ X ∧ exi_114 x x' ∈ D.prime_quotient_substitution_relations ∧
    ∀ x'', exi_114 x x'' ∈ D.prime_quotient_substitution_relations → x'' ∈ exists_local_analytic_factorization x'
def chart_minor_condition (M : ℕ) (𝒩 : Set (auxiliary_matrix_minor g n)) (ξ : ConvexCoordinateChart g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.rational_matrix_point_condition x ∧
  D.minor_fiber x ⊆ exists_local_analytic_factorization x ∧ ∃ x' ∈ D.minor_fiber x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def RationalAndLocalMatrixData (K : Equ_100) (ξ : κ → ℂ) : Set (κ → ℂ) := {coordinate_values | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ coordinate_values = fun i => σ (ξ i)}
def ht {k : Equ_100} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def field_height_constant (k : Equ_100) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def preserves_tagged_data (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def DifferentialHeightData (k : Equ_100) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def matrix_subspace_map_condition (ξ coordinate_values : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, preserves_tagged_data O σ ∧ coordinate_values = fun i => σ (ξ i)
end
def CoprimeTripleSequence {M : ℕ} (ξ : ConvexCoordinateChart g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def polynomial_list_admissible : Prop := ∀ g n, ThresholdIndexedPath fun M => ∀ (K : Equ_100) [NumberField K] (𝒢 : Set (MvPolynomial (is_projective_tensor_power g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, equivariant_polynomial_condition_1 K F) → ∃ (c κ : ℕ) (𝒩 : Set (auxiliary_matrix_minor g n)), 𝒩.Finite ∧ ∀ x ∈ period_solution_locus 𝒢, ∀ (k : Equ_100) [NumberField k],
    (∀ i, co M x i ∈ k) → point_set_condition_1 (period_solution_locus 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({coordinate_values ∈ RationalAndLocalMatrixData K (co M x) | mul_pair_matrix_eq_mul_single M X (co M x) coordinate_values}.ncard : ℝ) ≤ C ε * X ^ ε) →
      projective_point_field_condition x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ coordinate_values ∈ RationalAndLocalMatrixData K (co M x), chart_minor_condition M 𝒩 coordinate_values

def eliminant_differential_continuity_condition : Prop := ∀ (K : Equ_100) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : Equ_100) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = RationalAndLocalMatrixData K ξ \ {ξ} →
  (∀ coordinate_values ∈ T, ∀ (k' : Equ_100) [NumberField k'], k ≤ k' → (∀ i, coordinate_values i ∈ k') → DifferentialHeightData k' (matrix_subspace_map_condition ξ coordinate_values) (lam coordinate_values)) →
    field_height_constant k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ coordinate_values ∈ T, lam coordinate_values
def has_bounded_valuation_representation : Prop := ∀ g n, ThresholdIndexedPath fun M => ∀ (K : Equ_100) [NumberField K] (𝒢 : Set (MvPolynomial (is_projective_tensor_power g M n) ℂ)),
  (∀ F ∈ 𝒢, equivariant_polynomial_condition_1 K F) → ∃ C : ℝ, ∀ x ∈ period_solution_locus 𝒢, ∀ (k : Equ_100) [NumberField k] (y : ConvexCoordinateChart g M n → k) (t : ℝ), K ≤ k → dou_100 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → point_set_condition_1 (period_solution_locus 𝒢) x → DifferentialHeightData k (CoprimeTripleSequence (co M x)) t → ht y ≤ C * (field_height_constant k + t + Module.finrank ℚ k)
def finite_place_bound_condition_6 : Prop := ∀ g n, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (auxiliary_matrix_minor g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (coordinate_values : ConvexCoordinateChart g M n → ℂ) (k : Equ_100) [NumberField k] (y : ConvexCoordinateChart g M n → k), x.1 ∈ exi_130 g → dou_100 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, coordinate_values i ∈ k) →
    DifferentialHeightData k (fun O => matrix_subspace_map_condition (co M x) coordinate_values O ∧ (coordinate_values ≠ co M x ∨ CoprimeTripleSequence coordinate_values O)) (ht y / A + A ^ c) ∨
      chart_minor_condition M 𝒩 coordinate_values ∧ mul_pair_matrix_eq_mul_single M (A ^ c) (co M x) coordinate_values
def complex_span_of_rational_vectors : Prop := ∀ g n, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : Equ_100) [NumberField k] (y : ConvexCoordinateChart g M n → k),
  x.1 ∈ exi_130 g → (∀ i, (y i : ℂ) = co M x i) → projective_point_field_condition x ((Module.finrank ℚ k + ht y + 2) ^ c)
def polynomial_list_admissible_of_finite_place_bound : Prop := eliminant_differential_continuity_condition → has_bounded_valuation_representation → finite_place_bound_condition_6 → complex_span_of_rational_vectors → polynomial_list_admissible

def trace_bound_ideal_norm_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ C : ℝ, ∀ τ ∈ exi_130 g, ∀ (k : Equ_100) [NumberField k] (y : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → k),
  dou_100 M ∈ k → (∀ c, (y c : ℂ) = number_field_evaluation_estimate M τ c.1 / number_field_evaluation_estimate M τ c.2) → ht y ≤ C * (field_height_constant k + Module.finrank ℚ k)
def fourier_coefficient_estimate (σ : ℂ ≃+* ℂ) (τ τ' : WittCoordinateLift g) (u : ℕ → upper_half_plane_relation g ℤ) (p p' : power_series_order_ideal g → ℝ) (c : ℕ → power_series_order_ideal g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : power_series_order_ideal g → ℤ,
    σ (witt_series_eval τ (fun i => (a i : ℚ) / N) (eve_101 τ fun i => j * p i / N)) =
      s * witt_series_eval τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (eve_101 τ' fun i => j * (p' i + c N' i) / N)
def dedekind_extension_condition_13 : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u → (∀ p, ∃ p' c, fourier_coefficient_estimate σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, fourier_coefficient_estimate σ τ τ' u p p' c → fourier_coefficient_estimate σ τ τ' u q q' e → fourier_coefficient_estimate σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : upper_half_plane_relation g ℤ) p p' c, complex_of_rooted_direction_system τ * toR (exists_derivation_over_algebraic_extension φ) = toR (exists_derivation_over_algebraic_extension φ) * complex_of_rooted_direction_system τ → ScaledFiltrationCompatibility u u (exists_derivation_over_algebraic_extension φ) (exists_derivation_over_algebraic_extension φ') →
    fourier_coefficient_estimate σ τ τ' u p p' c → fourier_coefficient_estimate σ τ τ' u (toR (exists_derivation_over_algebraic_extension φ) *ᵥ p) (toR (exists_derivation_over_algebraic_extension φ') *ᵥ p') fun N => φ' *ᵥ c N
def equivariant_coordinate_bound (M : ℕ) (k : Equ_100) (τ : WittCoordinateLift g) (p : power_series_order_ideal g → ℝ) : Prop := ∀ c c', definable_exists_of_reindexing M τ p c / definable_exists_of_reindexing M τ p c' ∈ k
def number_field_prime_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c : ℕ, ∀ τ ∈ exi_130 g, ∀ (k : Equ_100) [NumberField k] (y : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → k),
  dou_100 M ∈ k → (∀ c, (y c : ℂ) = number_field_evaluation_estimate M τ c.1 / number_field_evaluation_estimate M τ c.2) → ∃ (G : AddSubgroup (power_series_order_ideal g → ℝ)) (q : (power_series_order_ideal g → ℝ) → ℝ),
    (∀ p, equivariant_coordinate_bound M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → k), (∀ c, (z c : ℂ) = definable_exists_of_reindexing M τ p c.1 / definable_exists_of_reindexing M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : upper_half_plane_relation g ℤ, complex_of_rooted_direction_system τ * toR (exists_derivation_over_algebraic_extension φ) = toR (exists_derivation_over_algebraic_extension φ) * complex_of_rooted_direction_system τ → ∀ p ∈ G, toR (exists_derivation_over_algebraic_extension φ) *ᵥ p ∈ G ∧
      q (toR (exists_derivation_over_algebraic_extension φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : power_series_order_ideal g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end is_admissible_matrix.galois_equivariant_correspondence_growth
