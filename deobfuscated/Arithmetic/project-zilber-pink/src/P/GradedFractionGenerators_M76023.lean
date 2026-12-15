import P.ExistsIntermediateFieldWithIndepGenera_M07519

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open MvPolynomial Matrix
open SiegelGeometry.F (Closed_1 matrix_domain_condition dim exists_valuation_comparison_family ProjectiveImageCriterion exists_column_choice_for_det_product ideal_locus_condition complex_point_set exists_primitive_element_over_basis)

section
variable {A : Type}
def log_height_le_finrank_mul (V : Set (A → ℂ)) (Z : Set A) (m : ℕ) : Prop := ∀ f : Fin (m + 1) → A → ℂ, (∀ i, f i ∈ V) →
  ∃ a : Fin (m + 1) → ℂ, a ≠ 0 ∧ ∀ y ∈ Z, ∑ i, a i * f i y = 0
def has_independent_restrictions (V : Set (A → ℂ)) (Z : Set A) (m : ℕ) : Prop := ∃ f : Fin m → A → ℂ, (∀ i, f i ∈ V) ∧
  ∀ a : Fin m → ℂ, (∀ y ∈ Z, ∑ i, a i * f i y = 0) → a = 0
def ideal_tuple_condition (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (e δ : ℕ) : Prop := ∀ k, log_height_le_finrank_mul (𝓕 k) Z (δ * (k + 1) ^ e)
structure GradedFractionGenerators (𝓕 : ℕ → Set (A → ℂ)) : Prop where
  algebraic_relation_of_cofinite_specializations : ∀ c : ℂ, (fun _ => c) ∈ 𝓕 0
  zero : ∀ k, 0 ∈ 𝓕 k
  add : ∀ k, ∀ f ∈ 𝓕 k, ∀ g ∈ 𝓕 k, f + g ∈ 𝓕 k
  mul : ∀ j k, ∀ f ∈ 𝓕 j, ∀ g ∈ 𝓕 k, f * g ∈ 𝓕 (j + k)
structure ProjectiveGradedGenerators {κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (𝓕 : ℕ → Set (A → ℂ)) (k₀ : ℕ) : Prop where
  transfer_invariant_valuation_predicate : GradedFractionGenerators 𝓕
  dyadic_quadratic_valuation_bound : ProjectiveImageCriterion X θ 𝒯 ∧ 0 < k₀ ∧ ∀ i, (θ · i) ∈ 𝓕 k₀
  full : ∀ j, ∀ f ∈ 𝓕 (k₀ * j), ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ X, f y = eval (θ y) P
def function_family_on_set (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) : Prop := Z.Nonempty ∧ ∀ j k, ∀ f ∈ 𝓕 j, ∀ g ∈ 𝓕 k, (∀ y ∈ Z, f y * g y = 0) →
  (∀ y ∈ Z, f y = 0) ∨ ∀ y ∈ Z, g y = 0
def complex_coordinate_family_condition_on {ι : Type} (Z : Set A) (s : A → ι → ℂ) : Prop := ∀ j (P : MvPolynomial ι ℂ), P.IsHomogeneous j →
  (∀ y ∈ Z, eval (s y) P = 0) → P = 0
end
def field_tower_derivation_property (P : ∀ {A κ : Type}, Set A → (A → κ → ℂ) → (ℕ → Set (A → ℂ)) → ℕ → Prop) : Prop :=
  ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 𝓕 k₀, ProjectiveGradedGenerators X θ 𝒯 𝓕 k₀ → P X θ 𝓕 k₀

def minimal_prime_principal_extension_bound : Prop := ∀ (κ : Type) [Fintype κ] (P Q : Ideal (MvPolynomial κ ℂ)) (f : MvPolynomial κ ℂ), P.IsPrime →
  Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes → exists_primitive_element_over_basis P ≤ exists_primitive_element_over_basis Q + 1
def polynomial_degree_condition_11 : Prop := ∀ (A : Type) (𝓕 : ℕ → Set (A → ℂ)) (Z Z' : Set A) (f s : A → ℂ) (w w₀ e δ : ℕ), GradedFractionGenerators 𝓕 → Z' ⊆ Z → 0 < w → 0 < w₀ →
  f ∈ 𝓕 w → s ∈ 𝓕 w₀ → (∀ y ∈ Z', f y = 0) → (∀ k, ∀ g ∈ 𝓕 k, ((∀ y ∈ Z, f y * g y = 0) → ∀ y ∈ Z, g y = 0) ∧
    ((∀ y ∈ Z', s y * g y = 0) → ∀ y ∈ Z', g y = 0)) → (ideal_tuple_condition 𝓕 Z (e + 1) δ → ideal_tuple_condition 𝓕 Z' e (δ * (w * w₀ + 1) ^ (e + 1))) ∧
      (ideal_tuple_condition 𝓕 Z 0 δ → Z' = ∅)
def prime_field_condition_10 : Prop := field_tower_derivation_property fun X θ 𝓕 _ => ∀ Z (T : Set _) (w w₀ δ e : ℕ), matrix_domain_condition X (exists_valuation_comparison_family θ) Z → ideal_tuple_condition 𝓕 Z (dim X (exists_valuation_comparison_family θ) Z) δ → T ⊆ 𝓕 w →
  0 < w → 0 < w₀ → (∀ y ∈ X, ∃ s ∈ 𝓕 w₀, s y ≠ 0) → ideal_tuple_condition 𝓕 (⋃₀ {W | dim X (exists_valuation_comparison_family θ) W = e ∧ Maximal (fun W => matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧
    W ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0}) W}) e (δ * (w * w₀ + 1) ^ dim X (exists_valuation_comparison_family θ) Z ^ 2)
def dedekind_domain_condition_22 : Prop := field_tower_derivation_property fun X θ 𝓕 _ => ∀ (N : ℕ) (W : Fin N → Set _), (∀ i, matrix_domain_condition X (exists_valuation_comparison_family θ) (W i)) → (∀ i j, W i ⊆ W j → i = j) →
  ∃ C, ∀ k (m : Fin N → ℕ), (∀ i, has_independent_restrictions (𝓕 k) (W i) (m i)) → has_independent_restrictions (𝓕 (k + C)) (⋃ i, W i) (∑ i, m i)
def height_bound_condition_3 : Prop := ∀ (A ι : Type) [Fintype ι] (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (z : A → ι → ℂ) (w e δ₀ C₀ : ℕ), GradedFractionGenerators 𝓕 → function_family_on_set 𝓕 Z →
  0 < w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ k, ∀ f ∈ 𝓕 (w * k), ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ Z, P.eval₂ (eval (z y)) (f y) = 0) →
  (∃ I : Fin (e + 1) → ι, complex_coordinate_family_condition_on Z fun y => z y ∘ I) → (∀ k, log_height_le_finrank_mul (𝓕 k) Z (δ₀ * (k + C₀) ^ e)) →
  ∃ δ C, 0 < δ ∧ δ ≤ e.factorial * w ^ e * δ₀ ∧ ideal_tuple_condition 𝓕 Z e δ ∧ (∀ k, has_independent_restrictions (𝓕 (w * (k + C))) Z (δ * (k + e).choose e)) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ e + 1) → A → ℂ), ∀ h ∈ 𝓕 j, (∃ y ∈ Z, h y ≠ 0) → (∀ i, g i ∈ 𝓕 (j + w * k) ∧
      ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧ ∀ y ∈ Z, ∀ t : ℂ, h y ≠ 0 → P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) →
      ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ Z, ∑ i, a i * g i y = 0
def intermediate_number_field_condition_13 : Prop := field_tower_derivation_property fun {_ κ} X θ 𝓕 k₀ => ∀ (K : Subfield ℂ) ξ (e d N : ℕ) (s : Fin (e + 1) → MvPolynomial κ ℂ) (p : Fin N → _),
  (∀ i, (s i).IsHomogeneous d ∧ ∀ μ, (s i).coeff μ ∈ K) → ideal_locus_condition θ K (exists_column_choice_for_det_product X θ K ξ) → eval (θ ξ) (s 0) ≠ 0 →
  AlgebraicIndependent K (fun i : Fin e => eval (θ ξ) (s i.succ) / eval (θ ξ) (s 0)) → (∀ i, p i ∈ exists_column_choice_for_det_product X θ K ξ ∧
    ∃ t : ℂ, t ≠ 0 ∧ ∀ j, eval (θ (p i)) (s j) = t * eval (θ ξ) (s j)) → (∀ i j, SiegelGeometry.HomogeneousEliminationData (θ (p i)) (θ (p j)) → i = j) →
  ∃ C, ∀ k, has_independent_restrictions (𝓕 (k₀ * (d * k + C))) (exists_column_choice_for_det_product X θ K ξ) (N * (k + e).choose e)
def field_restriction_condition : Prop := ∀ e, ∃ c : ℕ, ∀ (A : Type) (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (π : A → Fin (e + 1) → ℂ) f (w κ δ : ℕ), GradedFractionGenerators 𝓕 →
  function_family_on_set 𝓕 Z → ideal_tuple_condition 𝓕 Z e δ → 0 < w → (∀ i, (π · i) ∈ 𝓕 w) → complex_coordinate_family_condition_on Z π → f ∈ 𝓕 κ → (∃ y ∈ Z, f y ≠ 0) →
  ∃ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), j ≤ (w + κ + δ + 2) ^ c ∧ Φ ≠ 0 ∧ Φ.IsHomogeneous j ∧
    ∀ y ∈ Z, f y = 0 → eval (π y) Φ = 0
def scaled_integrality_and_embedding_bounds : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : ℕ) (x : (Fin e → Fin (κ + 1)) → Fin e → ℂ) (P : MvPolynomial (Fin e) ℂ),
  (∀ ν i, ‖x ν i - (ν i : ℕ)‖ ≤ Real.exp (-(κ + 2) ^ c)) → P.totalDegree ≤ κ → (∀ ν, eval (x ν) P = 0) → P = 0
def polynomial_identity_condition_5 : Prop := ∀ e, ∃ c : ℕ, ∀ (A : Type) (l : Filter A) (φ : A → ℂ) (u : A → Fin e → ℂ) (a : ℂ) (κ : ℕ) (B : ℝ)
  (P : MvPolynomial (Option (Fin e)) ℂ), Filter.Tendsto φ l (nhds a) → nhds 0 ≤ l.map u → P ≠ 0 → P.totalDegree ≤ κ → 0 ≤ B →
  (∀ μ, IsIntegral ℤ (P.coeff μ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (P.coeff μ)‖ ≤ Real.exp B) →
  (∀ᶠ y in l, eval (fun o => o.elim (φ y) (u y)) P = 0) → ∃ d : ℂ, d ≠ 0 ∧ ∀ b ∈ ({d, d * a} : Set ℂ),
    IsIntegral ℤ b ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ b‖ ≤ Real.exp (B + (κ + 2) ^ c)
def common_denominator_and_conjugate_bounds : Prop := ∀ r, ∃ c : ℕ, ∀ (k : IntermediateField ℚ ℂ) (x : Fin r → ℂ) (B : ℝ), FiniteDimensional ℚ k → 0 ≤ B →
  (∀ i, x i ∈ k ∧ ∃ d : ℂ, d ≠ 0 ∧ ∀ b ∈ ({d, d * x i} : Set ℂ), IsIntegral ℤ b ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ b‖ ≤ Real.exp B) →
  ∃ s : ℕ, 0 < s ∧ Real.log s ≤ (Module.finrank ℚ k + B + 2) ^ c ∧ ∀ i, IsIntegral ℤ (s * x i) ∧
    ∀ σ : ℂ ≃+* ℂ, ‖σ (x i)‖ ≤ Real.exp ((Module.finrank ℚ k + B + 2) ^ c)

section
variable {K : Type} [NormedField K] {n : ℕ}
def recursive_degree_bound_1 (c : ℝ) (g : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, ‖g i j‖ ≤ c
def matrix_complexity (g : Matrix (Fin n) (Fin n) K) : ℕ := (spectrum K g).ncard
end
def nonvanishing_and_subspace_selection : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) (G : Subgroup (GL (Fin n) K)) (c : ℝ),
  (∀ g ∈ G, ∃ a ∈ G, ∃ t ∈ G, ∃ b ∈ G, t.1.IsDiag ∧ g = a * t ^ 2 * b ∧ recursive_degree_bound_1 c a.1 ∧ recursive_degree_bound_1 c a⁻¹.1 ∧ recursive_degree_bound_1 c b.1 ∧ recursive_degree_bound_1 c b⁻¹.1) →
  ∃ c' : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, recursive_degree_bound_1 R g.1) → ∃ h ∈ G, ∀ g ∈ Δ, recursive_degree_bound_1 c' (h⁻¹ * g * h).1
def matrix_monoid_bound_of_bounded_traces : Prop := ∀ (K : Type) [NormedField K] (n : ℕ) (𝒮 : Submonoid (Matrix (Fin n) (Fin n) K)),
  (∀ a ∈ Submodule.span K (𝒮 : Set _), (∀ b ∈ 𝒮, (a * b).trace = 0) → a = 0) → (∀ g ∈ 𝒮, ‖g.trace‖ ≤ 1) → ∃ R, ∀ g ∈ 𝒮, recursive_degree_bound_1 R g
def intermediate_field_condition_46 : Prop := ∀ n m : ℕ, ∃ 𝒬 : Set (MvPolynomial (Fin n × Fin n) ℤ), ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (g : Matrix (Fin n) (Fin n) K), (spectrum K g).ncard ≤ m ↔ ∀ Q ∈ 𝒬, aeval (fun i => g i.1 i.2) Q = 0
def intermediate_field_condition_10 : Prop := ∀ (K : Type) [NormedField K] [CharZero K] [IsAlgClosed K] (n m : ℕ) (𝒮 : Submonoid (Matrix (Fin n) (Fin n) K))
  (t : ℕ → K), (∀ j, t j ≠ 0) → Filter.Tendsto t Filter.atTop (nhds 0) → (∀ g ∈ 𝒮, matrix_complexity g ≤ m) → ∀ a ∈ Submodule.span K
    {a | ∃ g : ℕ → _, (∀ j, g j ∈ 𝒮) ∧ Filter.Tendsto (fun j => (t j)⁻¹ • (g j - 1)) Filter.atTop (nhds a)}, matrix_complexity a ≤ m
def analytic_derivative_condition_77 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (𝒮 : Submonoid (Matrix (Fin n) (Fin n) K)), ∃ 𝒮' : Submonoid (Matrix (Fin n) (Fin n) K),
  ∀ g, g ∈ 𝒮' ↔ ∀ Q : MvPolynomial (Fin n × Fin n) K, (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
def power_series_valuation_hypothesis : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : IntermediateField ℚ ℂ) [NumberField L] [NumberField.IsTotallyReal L] [IsGalois ℚ L]
  (j : L →+* PadicAlgCl l) (s : Finset (PadicAlgCl l)), ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : L ≤ F)
    (j' j'' : F →+* PadicAlgCl l), NumberField.IsTotallyReal F ∧
    (∀ a, j' (IntermediateField.inclusion h a) = j a ∧ j'' (IntermediateField.inclusion h a) = j a) ∧
    (∀ b ∈ s, b ∈ Submodule.span ℚ_[l] (Set.range j')) ∧ (∃ a, ‖j' a‖ ≠ ‖j'' a‖) ∧
    ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* PadicAlgCl l, (∃ a, ‖j' a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j' a
end finite_scale_index.indexed_polynomial_row
