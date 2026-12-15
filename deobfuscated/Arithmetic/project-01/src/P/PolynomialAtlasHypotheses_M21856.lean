import P.NormalizedWeightCoordinates_M20087
import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.ExistsSymplecticActionWithShift_M15912

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure NumberFieldUltrafilterData where
  𝒰 : Ultrafilter ℕ
  k : ℕ → Equ_100
  exists_extension_matrix_data : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  exi_138 : Tendsto (fun m => (@field_height_constant (k m) (exists_extension_matrix_data m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev NumberFieldUltrafilterData.G (S : NumberFieldUltrafilterData) := Germ (S.𝒰 : Filter ℕ) ℂ
def NumberFieldUltrafilterData.ht (S : NumberFieldUltrafilterData) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.exists_extension_matrix_data m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def NumberFieldUltrafilterData.exists_congruent_lift_of_small_coordinates (S : NumberFieldUltrafilterData) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def NumberFieldUltrafilterData.o (S : NumberFieldUltrafilterData) : Set S.G := {a | ∃ x, a = S.exists_congruent_lift_of_small_coordinates x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def NumberFieldUltrafilterData.Pol_101 (S : NumberFieldUltrafilterData) : Set S.G := {a | ∃ x C, a = S.exists_congruent_lift_of_small_coordinates x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def dedekind_valuation_condition_1 : Prop := ∀ S : NumberFieldUltrafilterData, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.Pol_101 ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.exists_congruent_lift_of_small_coordinates x) → S.exists_congruent_lift_of_small_coordinates x ∈ k₀
def polynomial_atlas_arithmetic_condition : Prop := ∀ (S : NumberFieldUltrafilterData) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (h_loc_4391 : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (reduction_of_canonical_height_hypotheses : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.exists_congruent_lift_of_small_coordinates (ξ j) ∈ S.Pol_101) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.exists_congruent_lift_of_small_coordinates (ξ j))) = ρ →
  (∀ i j, δ i (S.exists_congruent_lift_of_small_coordinates (ξ j)) = S.exists_congruent_lift_of_small_coordinates (h_loc_4391 i j)) → (∀ m, @DifferentialHeightData (S.k m) (S.exists_extension_matrix_data m) (reduction_of_canonical_height_hypotheses m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (eta_100 : Fin ρ → Bool),
      (Matrix.of fun i j => h_loc_4391 i (I j) m).det ≠ 0 ∧ (∀ j, eta_100 j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ reduction_of_canonical_height_hypotheses m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => h_loc_4391 i (I j) m).det) -
        ∑ j, if eta_100 j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * complex_vector_height (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def polynomial_atlas_prime_condition : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ h_loc_4391 : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => h_loc_4391 m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, h_loc_4391 m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (h_loc_4391 m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def eventual_vanishing_along_polynomial_ode : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def tendsto_padic_of_pow_dvd_sub (M : ℕ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) (z : Fin g → ℂ) : ℂ := witt_series_eval τ (fun i => ((c i : ℕ) : ℚ) / M) z
def deriv_div_sub_of_eigenvectors (M : ℕ) (τ : WittCoordinateLift g) (c₁ : FiniteRelationWitnesses g M) (z v : Fin g → ℂ) (c : FiniteRelationWitnesses g M) : ℂ :=
  deriv (fun s : ℂ => tendsto_padic_of_pow_dvd_sub M τ c (z + s • v) / tendsto_padic_of_pow_dvd_sub M τ c₁ (z + s • v)) 0
def valuation_bound_mapped_linear_sum (M : ℕ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => tendsto_padic_of_pow_dvd_sub M τ c (z + s • v)) 0
def transform_germ_unique (M : ℕ) (τ : WittCoordinateLift g) (c₀ : FiniteRelationWitnesses g M) (p q : FiniteRelationWitnesses g M → ℂ) : Option (Fin 4 × FiniteRelationWitnesses g M) → ℂ :=
  fun o => o.elim (dou_100 M) fun i => ![tangent_minor_cross_identity M c₀ τ, fun c => (tangent_minor_cross_identity M c₀ τ c)⁻¹, p, q] i.1 i.2
def dedekind_domain_condition_22 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : FiniteRelationWitnesses g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (power_series_order_ideal g → Fin 2) → ℕ) (p : (power_series_order_ideal g → Fin 2) → Fin 4 → FiniteRelationWitnesses g M), ∀ τ ∈ exi_130 g, ∀ z w,
    2 ^ g * (tendsto_padic_of_pow_dvd_sub M τ a (z + w) * tendsto_padic_of_pow_dvd_sub M τ b (z - w) * number_field_evaluation_estimate M τ c * number_field_evaluation_estimate M τ c') = ∑ η, dou_100 M ^ n η *
      (tendsto_padic_of_pow_dvd_sub M τ (p η 0) z * tendsto_padic_of_pow_dvd_sub M τ (p η 1) z * tendsto_padic_of_pow_dvd_sub M τ (p η 2) w * tendsto_padic_of_pow_dvd_sub M τ (p η 3) w)
def dedekind_ideal_property : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (FiniteRelationWitnesses g M)) (c₀ c₁ : FiniteRelationWitnesses g M),
  ∃ (𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ),
    ∀ τ ∈ exi_130 g, {c | number_field_evaluation_estimate M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, tendsto_padic_of_pow_dvd_sub M τ c₁ z ≠ 0 →
      (∀ c, deriv_div_sub_of_eigenvectors M τ c₁ z v c = ∑ b, MvPolynomial.aeval (transform_germ_unique M τ c₀ 0 fun e => tendsto_padic_of_pow_dvd_sub M τ e z / tendsto_padic_of_pow_dvd_sub M τ c₁ z) (𝒟 c b) *
        deriv_div_sub_of_eigenvectors M τ c₀ 0 v b) ∧ valuation_bound_mapped_linear_sum M τ c₁ z v - valuation_bound_mapped_linear_sum M τ c₀ 0 v =
        MvPolynomial.aeval (transform_germ_unique M τ c₀ (deriv_div_sub_of_eigenvectors M τ c₀ 0 v) fun e => tendsto_padic_of_pow_dvd_sub M τ e z / tendsto_padic_of_pow_dvd_sub M τ c₁ z) W
def bounded_change_of_theta_derivative_coordinates : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ exi_130 g, ∀ (k : Equ_100) (c₀ c₁ : FiniteRelationWitnesses g M) (z : Fin g → ℂ)
  (u x : FiniteRelationWitnesses g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), dou_100 M ∈ k → number_field_evaluation_estimate M τ c₀ ≠ 0 → tendsto_padic_of_pow_dvd_sub M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = tangent_minor_cross_identity M c₀ τ c ∧ (x c : ℂ) = tendsto_padic_of_pow_dvd_sub M τ c z / tendsto_padic_of_pow_dvd_sub M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (FiniteRelationWitnesses g M) (FiniteRelationWitnesses g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, deriv_div_sub_of_eigenvectors M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * deriv_div_sub_of_eigenvectors M τ c₁ z w c
def dedekind_arithmetic_condition_68 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → WittCoordinateLift (g + r)) (h_loc_4391 : ℕ → is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ theta_coordinate_value_pow_four_transform g r) →
  (∀ j, δ (fun m => definable_coordinate_bounds (is_admissible_matrix.co M (T m)) j : ℕ → ℂ) = (fun m => h_loc_4391 m j : ℕ → ℂ)) →
  (∀ c c' m, h_loc_4391 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : WittCoordinateLift (g + r), Δ.IsSymm ∧ local_component_lifting Δ = 0 ∧
    ∀ j, is_admissible_matrix.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => definable_coordinate_bounds (is_admissible_matrix.co M (T m + s • Δ)) j) (h_loc_4391 m j) 0
def theta_support_exponent_balance : Prop := IntegralMatrixHypotheses fun g r M 𝔲 D => (∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (k : Equ_100) (e : is_admissible_complex_matrix g r M → ℤ), dou_100 M ∈ k →
    (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (map_mod_principal S) = 0) →
      ∏ j, is_admissible_matrix.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ theta_coordinate_value_pow_four_transform g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (map_mod_principal S) = 0
def dedekind_lift_condition_1 : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def exists_integral_regular_representation (N : ℕ) (τ : WittCoordinateLift g) (z : Fin g → ℂ) (I : Option (Fin g) → FiniteRelationWitnesses g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (tendsto_padic_of_pow_dvd_sub N τ (I i) z) fun l =>
    deriv (fun s : ℂ => tendsto_padic_of_pow_dvd_sub N τ (I i) (z + s • Pi.single l 1)) 0).det
def dedekind_number_field_condition_49 : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ exi_130 g, ∀ z, exists_integral_regular_representation N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ exi_130 g, ∀ l : power_series_order_ideal g → ℤ, NaturalScalarFamilyCondition (number_field_evaluation_estimate M τ) → NaturalScalarFamilyCondition (exists_integral_regular_representation N τ (eve_101 τ fun i => l i / M)) →
    (g + 2) * complex_vector_height (number_field_evaluation_estimate M τ) ≤ complex_vector_height (exists_integral_regular_representation N τ (eve_101 τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × FiniteRelationWitnesses g N) ℂ)), ∀ τ ∈ exi_130 g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → power_series_order_ideal g → ℝ, MvPolynomial.eval (fun v => definable_exists_of_reindexing N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → power_series_order_ideal g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => definable_exists_of_reindexing N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def dedekind_integrality_condition_3 : Prop := integral_differential_tensor_lattice → exists_symplectic_action_with_shift → dedekind_valuation_condition_1 → polynomial_atlas_arithmetic_condition → dedekind_arithmetic_condition_68 → dedekind_number_field_condition_49 → trace_bound_ideal_norm_condition
def number_field_valuation_of_dedekind_lifting : Prop := integral_differential_tensor_lattice → trace_bound_ideal_norm_condition → dedekind_valuation_condition_1 → polynomial_atlas_arithmetic_condition → eventual_vanishing_along_polynomial_ode → dedekind_ideal_property → bounded_change_of_theta_derivative_coordinates → dedekind_arithmetic_condition_68 → theta_support_exponent_balance → dedekind_lift_condition_1 → analytic_continuity_condition_1 → height_bound_of_differential_height_data

end is_admissible_matrix.galois_equivariant_correspondence_growth
