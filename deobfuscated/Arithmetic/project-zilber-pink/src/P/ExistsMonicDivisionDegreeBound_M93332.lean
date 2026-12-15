import P.SquareCornerBounds_M28939
import P.ExistsUniformAdjointResidualBound_M65024
import P.BoundedMatrixComparison_M76950
import P.IsTranscendenceBasisSumElim_M78806
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.H
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval pderiv X rename)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht field_height_constant DifferentialHeightData definable_coordinate_bounds TorusCoordinateRealization NormalizedWeightCoordinates witt_lift_set_point_condition Gal_100 tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open is_admissible_matrix.galois_equivariant_correspondence_growth.K (polynomial_coordinate_transform pointwise_sum_mem exists_section_derivative_matrix transform_polynomial_pair)

def rational_coefficient_bound {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ scalar_extension_condition_1.ClosedProjectiveEmbedding P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def CanonicalAnticommutationRelations (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | rational_coefficient_bound N f ∧ aeval x f = 0}
def exists_monic_division_degree_bound (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def PadicIsometricAction (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, exists_monic_division_degree_bound y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [exists_monic_division_degree_bound, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [exists_monic_division_degree_bound]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [exists_monic_division_degree_bound, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev weighted_residue_bound (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := PadicIsometricAction (CanonicalAnticommutationRelations N x) c x
structure PadicComplexRealization (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : scalar_extension_condition_1.Indep (fun i : I => x i) Z
  sz : ∀ j, scalar_extension_condition_1.ClosedProjectiveEmbedding (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : Equ_100}
def block_mem_lie_algebra_iff (x : ι → k) : ι → ℂ := fun i => x i
def coordinate_approximation (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = block_mem_lie_algebra_iff x ∧
  HasDerivAt y (block_mem_lie_algebra_iff v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ CanonicalAnticommutationRelations N x, aeval (y s) f = 0
def analytic_charts_on_homogeneous_zero_locus (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ weighted_residue_bound N x c, coordinate_approximation N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (block_mem_lie_algebra_iff x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (block_mem_lie_algebra_iff x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ CanonicalAnticommutationRelations N x, aeval y f = 0) ∧
    Module.finrank k (weighted_residue_bound N x c) ≤ Module.finrank ℂ (PadicIsometricAction (CanonicalAnticommutationRelations N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ PadicIsometricAction (CanonicalAnticommutationRelations N x) c y, exists_monic_division_degree_bound y v f = 0
variable [NumberField k]
def power_series_lift_of_generators (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, padic_series_coeff (x i)
def submodule_valuation_approximation_condition (N : ℕ) (x : ι → k) (c : Finset ι) (reduction_of_canonical_height_hypotheses : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (eta_100 : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (weighted_residue_bound N x c) → (∀ i, d i ∈ weighted_residue_bound N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, eta_100 j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ reduction_of_canonical_height_hypotheses O → v (x (m j)) = 1) ∧ ∀ E R, coordinate_subspace_1 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        FiniteEvaluationScheme v (signed_coordinate_entry_1 eta_100 (x ∘ m) fun i j => d i (m j)) (coordinate_absolute_weight v eta_100 (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      padic_series_coeff (y / y') ≤ a * Y + n * (ht t + 1)
structure PairedRepresentationBounds (N : ℕ) (x : ι → k) (c : Finset ι) (reduction_of_canonical_height_hypotheses : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  analytic_reduction_of_algebraic_bounds : analytic_charts_on_homogeneous_zero_locus N x c
  fr : submodule_valuation_approximation_condition N x c reduction_of_canonical_height_hypotheses Y
  zero : weighted_residue_bound N x c = ⊥ → ht x ≤ exists_ring_maps_with_nilpotent_images 5 N * Y
end
structure ReducedDiagonalBounds (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  exists_ring_maps_with_nilpotent_images : ∀ X, exists_ring_maps_with_nilpotent_images 9 X ≤ G X
def absolute_value_growth_function_condition (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), ContainsSpecialLinear_1 Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, scalar_extension_condition_1.ClosedProjectiveEmbedding (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), polynomial_coordinate_transform ρ x v → scalar_extension_condition_1.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, exists_section_derivative_matrix x v (a w) ≠ 0) → (∀ w, exists_section_derivative_matrix x v (b w) ≠ 0) →
      pointwise_sum_mem (exists_section_derivative_matrix x v) (fun I s => transform_polynomial_pair (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def continuous_measure_condition_4 : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (rational_coefficient_bound a f → a ≤ b → rational_coefficient_bound b f) ∧
  (rational_coefficient_bound a f → rational_coefficient_bound b f' → rational_coefficient_bound (a + b) (f * f')) ∧ (rational_coefficient_bound a f → rational_coefficient_bound a f' → rational_coefficient_bound (a + 1) (f + f') ∧ rational_coefficient_bound (a + 1) (f - f')) ∧
  (∀ i, rational_coefficient_bound 1 (X i : MvPolynomial σ ℚ) ∧ (rational_coefficient_bound a f → rational_coefficient_bound (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → rational_coefficient_bound a (n : MvPolynomial σ ℚ)) ∧ rational_coefficient_bound 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), rational_coefficient_bound a f → rational_coefficient_bound a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, rational_coefficient_bound a (F i)) → rational_coefficient_bound (a + t.card) (∑ i ∈ t, F i) ∧
    rational_coefficient_bound (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding P a (2 ^ a) → rational_coefficient_bound a (MvPolynomial.map (Int.castRingHom ℚ) P)
def number_field_absolute_value_condition_29 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : Equ_100) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, coordinate_approximation N x c v → v ∈ weighted_residue_bound N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ weighted_residue_bound N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ weighted_residue_bound N' x' c', v ∘ e ∈ weighted_residue_bound N x c) ∧
    (∀ v, coordinate_approximation N' x' c' v → coordinate_approximation N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ weighted_residue_bound N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ weighted_residue_bound N' x' c', v ∘ e = 0 → v ∘ e' ∈ weighted_residue_bound N x c
def polynomial_condition_over_number_field : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  ContainsSpecialLinear_1 s → c ⊆ b → (∀ n, exists_ring_maps_with_nilpotent_images 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, PadicComplexRealization x c b (exists_ring_maps_with_nilpotent_images 1 (f^[i] s)) (f^[i + 1] s) I p
def power_series_subspace_bound_transfer : Prop := ∀ (ι : Type) [Fintype ι] (k : Equ_100) (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinear_1 σ → Fintype.card ι ≤ σ →
  exists_ring_maps_with_nilpotent_images 6 σ ≤ Z → PadicComplexRealization x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = block_mem_lie_algebra_iff x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ CanonicalAnticommutationRelations σ x, aeval (η t) f = 0
def finite_comparison_of_smooth_adjoin : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : Equ_100) (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinear_1 σ →
  Fintype.card ι ≤ σ → exists_ring_maps_with_nilpotent_images 6 σ ≤ Z → PadicComplexRealization x c b σ Z I p → analytic_charts_on_homogeneous_zero_locus σ x c ∧ Module.finrank k (weighted_residue_bound σ x c) = (I \ c).card ∧
    (∀ v ∈ weighted_residue_bound σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ weighted_residue_bound σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def number_field_absolute_value_condition_48 : Prop := ∀ (ι : Type) [Fintype ι] (k : Equ_100) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinear_1 σ →
  Fintype.card ι ≤ σ → PadicComplexRealization x c b σ Z I p → ht x ≤ exists_ring_maps_with_nilpotent_images 4 σ * (power_series_lift_of_generators x I + 1)
def number_field_absolute_value_condition_68 : Prop := ∀ G, ReducedDiagonalBounds G → absolute_value_growth_function_condition G → ∀ (ι : Type) [Fintype ι] (k : Equ_100) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p reduction_of_canonical_height_hypotheses
  (t : ℝ), ContainsSpecialLinear_1 σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → PadicComplexRealization x c b σ (G Z) I p → DifferentialHeightData k reduction_of_canonical_height_hypotheses t →
    submodule_valuation_approximation_condition σ x c reduction_of_canonical_height_hypotheses (2 * ht x / Z + G Z * (field_height_constant k + Module.finrank ℚ k) + t + 2 * power_series_lift_of_generators x c + σ)
def valuation_extension_condition_181 : Prop := ∀ G, ReducedDiagonalBounds G → absolute_value_growth_function_condition G → ∀ (ι : Type) [Fintype ι] (k : Equ_100) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) reduction_of_canonical_height_hypotheses (t h : ℝ), ContainsSpecialLinear_1 s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → DifferentialHeightData k reduction_of_canonical_height_hypotheses t → power_series_lift_of_generators x b ≤ h + power_series_lift_of_generators x c →
  (∀ v ∈ weighted_residue_bound s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → power_series_lift_of_generators x c + (field_height_constant k + t + Module.finrank ℚ k) ≤ Y → PairedRepresentationBounds σ x c reduction_of_canonical_height_hypotheses Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (power_series_lift_of_generators x c + (field_height_constant k + t + Module.finrank ℚ k))
def power_series_valuation_hypothesis : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : Equ_100) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), analytic_charts_on_homogeneous_zero_locus N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ weighted_residue_bound N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ weighted_residue_bound N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (weighted_residue_bound N x c) ≤ Module.finrank k (weighted_residue_bound N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ rational_coefficient_bound N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = block_mem_lie_algebra_iff (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ CanonicalAnticommutationRelations N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def number_field_absolute_value_condition_79 : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  ContainsSpecialLinear_1 N → Fintype.card σ ≤ N → rational_coefficient_bound N f → coordinate_subspace_1 v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ exists_ring_maps_with_nilpotent_images 3 N
def projective_box_power_comparison : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def bounded_data_for_prescribed_zero_set : Prop := ∀ g M R, 4 ∣ M → 0 < M → ContainsSpecialLinear_1 R → g ≤ R → M ≤ R → ∀ (Z : Set (FiniteRelationWitnesses g M)) (c₀ : FiniteRelationWitnesses g M),
  ∃ (𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M) (W : FiniteRelationWitnesses g M → is_admissible_sequence g M), (∀ c, rational_coefficient_bound (exists_ring_maps_with_nilpotent_images 5 R) (W c) ∧ ∀ a b, rational_coefficient_bound (exists_ring_maps_with_nilpotent_images 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} = Z → c₀ ∉ Z → GradedVanishingFiltration τ c₀ 𝒟 W
def number_field_product_bound : Prop := ∀ g M R, 4 ∣ M → 0 < M → ContainsSpecialLinear_1 R → g ≤ R → M ≤ R → ∀ τ ∈ exi_130 g, ∀ (k : Equ_100) (c₀ c₁ : FiniteRelationWitnesses g M)
  (z : Fin g → ℂ) (u x : FiniteRelationWitnesses g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), galois_equivariant_correspondence_growth.dou_100 M ∈ k → number_field_evaluation_estimate M τ c₀ ≠ 0 → tendsto_padic_of_pow_dvd_sub M τ c₁ z ≠ 0 →
  coordinate_subspace_1 v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = tangent_minor_cross_identity M c₀ τ c ∧ (x c : ℂ) = tendsto_padic_of_pow_dvd_sub M τ c z / tendsto_padic_of_pow_dvd_sub M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → k, (∀ b c, v (A b c) ≤ E ^ exists_ring_maps_with_nilpotent_images 5 R) ∧
      ∀ w b, deriv_div_sub_of_eigenvectors M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * deriv_div_sub_of_eigenvectors M τ c₁ z w c
def indexed_period_witness_of_nonvanishing : Prop := ∀ g M, Ari_100 7 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (c₀ : analytic_index_space r → FiniteRelationWitnesses g M) (k : Equ_100)
  (x v : Option (is_admissible_complex_matrix g r M) → k) (c : Finset (Option (is_admissible_complex_matrix g r M))), (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = galois_equivariant_correspondence_growth.dou_100 M →
  (∀ p, (x (some p) : ℂ) = is_admissible_matrix.co M T p / is_admissible_matrix.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  coordinate_approximation (E 10 R) x c v → ∃ Δ : WittCoordinateLift (g + r), Δ.IsSymm ∧ local_component_lifting Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = deriv_div_sub_of_eigenvectors M (local_component_lifting T) (c₀ p.1) (nonpos_of_binary_coordinates T p.1) (nonpos_of_binary_coordinates Δ p.1) p.2
def bounded_integer_data_of_bijective_pairing : Prop := ∀ r R (𝔲 : is_admissible_matrix.Sub r) (s : Finset (galois_equivariant_correspondence_growth.InvolutionPreservingRepresentation r)), ContainsSpecialLinear_1 R → r ≤ R → finite_index_span_condition 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => galois_equivariant_correspondence_growth.map_mod_principal S.1 m.1) → ∃ (n : ℤ) (e : galois_equivariant_correspondence_growth.InvolutionPreservingRepresentation r → analytic_index_space r → ℤ), n ≠ 0 ∧ n.natAbs ≤ exists_ring_maps_with_nilpotent_images 5 R ∧
    (∀ μ, subset_polynomial 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ exists_ring_maps_with_nilpotent_images 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, subset_polynomial 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def integer_exponents_for_polynomial_family : Prop := ∀ g r M (𝔲 : is_admissible_matrix.Sub r) (D : dist_le_of_observable_family_close g r M 𝔲) R, ContainsSpecialLinear_1 R → EncodingSizeBounds D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : analytic_index_space r → FiniteRelationWitnesses g M), FiniteMatrixPresentation R 𝒢 → ∃ e : Fin D.n → analytic_index_space r → ℤ, (∀ i, subset_polynomial 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a, (∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : WittCoordinateLift (g + r)) (S : WittCoordinateLift r),
      Δ.IsSymm → local_component_lifting Δ = 0 → S.IsSymm → witt_lift_set_point_condition 𝔲 (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) T →
      (∀ f ∈ CanonicalAnticommutationRelations (exists_ring_maps_with_nilpotent_images 2 R) (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (adjoin_image_eq_top_of_base_change c₀ e (analytic_at_orbit_coordinates T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → analytic_index_space r → ℤ), (∀ χ, subset_polynomial 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), adjoin_image_eq_top_of_base_change c₀ e' (analytic_at_orbit_coordinates T Δ S s) j = adjoin_image_eq_top_of_base_change c₀ e' T j
def height_le_mul_field_constant_add_finrank : Prop := ∀ g M, Ari_100 7 g M → ∀ R, rep_top_eq_smul g 0 M R → ∀ τ ∈ exi_130 g, ∀ (k : Equ_100) [NumberField k] (y : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → k),
  galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ c, (y c : ℂ) = definable_coordinate_bounds (number_field_evaluation_estimate M τ) c) → ht y ≤ E 20 R * (field_height_constant k + Module.finrank ℚ k)
def integral_form_condition : Prop := uniform_matrix_bound_1 7 fun g r M 𝔲 D _ => ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (k : Equ_100) (e : is_admissible_complex_matrix g r M → ℤ), galois_equivariant_correspondence_growth.dou_100 M ∈ k →
  (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (galois_equivariant_correspondence_growth.map_mod_principal S) = 0) → ∏ j, is_admissible_matrix.co M T j ^ e j ∈ k

end differentiable_function_integral_estimate.H
