import P.PadicComplexValuation_M58199

set_option autoImplicit false
noncomputable section
namespace Ana_100.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

def compatible_level_coordinates {ι : Type} {ρ : ℕ} (β : Fin ρ → PadicComplexValuation ι) (S : Set (ι → ℂ)) : Prop := ∀ a : Fin ρ → ℂ, (∀ x ∈ S, eval x (∑ i, a i • β i) = 0) → a = 0
def intermediate_field_continuity : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)), (p.IsPrime → (gen p).NeBot ∧ (∀ g, (∀ x ∈ period_solution_locus p, eval x g = 0) → g ∈ p) ∧ ∀ S,
    (S ∈ gen p ↔ ∃ g ∉ p, ∀ x ∈ period_solution_locus p, eval x g ≠ 0 → x ∈ S) ∧ ((∃ᶠ x in gen p, x ∈ S) ↔ ∀ g ∉ p, ∃ x ∈ S, x ∈ period_solution_locus p ∧ eval x g ≠ 0)) ∧
  (∀ ρ (β : Fin ρ → PadicComplexValuation ι) S, compatible_level_coordinates β S → ∃ x : Fin ρ → ι → ℂ, (∀ i, x i ∈ S) ∧ (Matrix.of fun i => ev β (x i)).det ≠ 0) ∧
  (∀ (κ : Type) (s : κ → PadicComplexValuation ι) (τ : ProductFieldAutomorphism) x, ev (exists_ring_maps_with_nilpotent_images τ s) (τ ∘ x) = τ ∘ ev s x) ∧ (IsClosed (period_solution_locus p) ∧ ∀ τ, period_solution_locus (transport_ideal τ p) = (τ ∘ ·) '' period_solution_locus p) ∧
    ∀ (ψ : bounded_correction_condition ι), (∀ τ z, ψ.at τ z ∈ Set.Icc (0 : ℝ) ψ.t) ∧ (∀ τ, Measurable (ψ.at τ)) ∧
    (∀ x, Measurable fun τ : ProductFieldAutomorphism => ψ.at τ (τ ∘ x)) ∧ ∀ τ z, ev (exists_ring_maps_with_nilpotent_images τ (Sum.elim ψ.a ψ.b)) z ≠ 0 → ContinuousAt (ψ.at τ) z
def intermediate_field_continuity_condition_4 : Prop := ∀ (ι : Type) (p : Ideal (PadicComplexValuation ι)), p.IsPrime → ∀ B L M : RootCorootAxioms p, (B ≤ L → Sub B L) ∧ (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M)) ∧
  (Sub B L → ∀ n, Sub (B ^ n) (L ^ n)) ∧ (M ≠ ⊥ → M.FG → Sub B (B * M)) ∧ (∀ n, B.FG → B ^ (n + 1) ≤ L * B ^ n → Sub B L) ∧
  (Sub B L → ∃ N : RootCorootAxioms p, N ≠ ⊥ ∧ N.FG ∧ ∀ (j : ℕ) (E : RootCorootAxioms p), E.FG → L.FG → Module.finrank ℂ ↥(B ^ j * E) ≤ Module.finrank ℂ ↥(L ^ j * E * N)) ∧
  ∀ (κ κ' : Type) [Finite κ] [Finite κ'] (s : κ → PadicComplexValuation ι) (s' : κ' → PadicComplexValuation ι), (map_aeval_eq_zero_of_ker_le p s).FG ∧ (map_aeval_eq_zero_of_ker_le p s = ⊥ ↔ ∀ k, s k ∈ p) ∧ map_aeval_eq_zero_of_ker_le p (fun k : κ × κ' => s k.1 * s' k.2) = map_aeval_eq_zero_of_ker_le p s * map_aeval_eq_zero_of_ker_le p s' ∧
    ∀ (I : Type) [Fintype I] (μ : I → Type) (t : ∀ i, μ i → PadicComplexValuation ι), map_aeval_eq_zero_of_ker_le p (fun k : ∀ i, μ i => ∏ i, t i (k i)) = ∏ i, map_aeval_eq_zero_of_ker_le p (t i)
def continuous_field_condition_1 : Prop := ∀ (ι κ κ' Ω : Type) [Finite κ] [Finite κ'] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → PadicComplexValuation ι) (b : κ' → PadicComplexValuation ι), (∃ k, aeval y (s k) ≠ 0) →
  let K := IntermediateField.adjoin ℂ (ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators fun k => aeval y (s k)); let P := ∃ m, Sub (map_aeval_eq_zero_of_ker_le (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y) b) (map_aeval_eq_zero_of_ker_le (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y) s ^ (m + 1))
  (P → ∀ x ∈ ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators fun k => aeval y (b k), IsAlgebraic K x) ∧ ((∀ k, IsAlgebraic K (aeval y (b k))) → P)
def erdos_szemeredi_pair_of_filtration : Prop := intermediate_field_continuity_condition_4 → continuous_field_condition_1 → eventual_linear_change_height_criterion
def ideal_tuple_condition {ι : Type} {r : ℕ} (p : Ideal (PadicComplexValuation ι)) (q : Fin (r + 1) → PadicComplexValuation ι) (δ : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y = p →
  AlgebraicIndependent ℂ (fun i : Fin r => aeval y (q i.succ) / aeval y (q 0)) ∧ aeval y (q 0) ≠ 0 ∧
    (IntermediateField.adjoin ℂ (ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators fun k => aeval y (q k))).relfinrank (IntermediateField.adjoin ℂ (Set.range y)) = δ
def hilbert_growth_and_ideal_tuple_of_special_linear : Prop := uniform_analytic_principle fun ι _ p r => ∀ q : Fin (r + 1) → PadicComplexValuation ι, ContainsSpecialLinear_1 p q → ∃ δ, has_hilbert_growth (map_aeval_eq_zero_of_ker_le p q) r δ ∧ ideal_tuple_condition p q δ
def continuous_field_embedding_condition : Prop := intermediate_field_continuity_condition_4 → coordinate_linear_map_2 → hilbert_growth_and_ideal_tuple_of_special_linear → padic_complex_absolute_value_condition
def intermediate_field_continuity_5 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (q : Fin (r + 1) → PadicComplexValuation ι) δ, 0 < δ → ideal_tuple_condition p q δ → ∀ g ∉ p, ∃ (w : PadicComplexValuation (Fin r)) (χ : Polynomial (PadicComplexValuation (Fin r))) (a : ι → Polynomial (PadicComplexValuation (Fin r))),
  w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → (χ.map (eval t)).natDegree = δ ∧ (χ.map (eval t)).Separable ∧ (∀ z ∈ projection_inverse_identities p q t, eval z g ≠ 0) ∧
    Set.BijOn (fun θ i => (a i).eval₂ (eval t) θ / eval t w) {θ | χ.eval₂ (eval t) θ = 0} (projection_inverse_identities p q t)
def measure_and_integral_fiber_counting_formula : Prop := ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  (F : X → Set Y) (U : Set X) (δ : ℕ) (ν : Measure X) [IsProbabilityMeasure ν], IsOpen U → ν Uᶜ = 0 → 0 < δ → (∀ t ∈ U, ∃ σ : Fin δ → X → Y, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = F t') → ∃ m : Measure Y, IsProbabilityMeasure m ∧
      (∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ F t).encard ∂ν) ∧ ∀ φ : Y → ℝ, Measurable φ → (∃ c, ∀ y, |φ y| ≤ c) → δ * ∫ y, φ y ∂m = ∫ t, ∑ᶠ y ∈ F t, φ y ∂ν
def eval_zero_set_volume_zero : Prop := ∀ r (w : PadicComplexValuation (Fin r)), w ≠ 0 → volume {t : Fin r → ℂ | eval t w = 0} = 0
def polynomial_family_criterion_3 : Prop := eval_zero_set_volume_zero → hilbert_growth_and_ideal_tuple_of_special_linear → intermediate_field_continuity_5 → measure_and_integral_fiber_counting_formula → polynomial_identity_condition_1
def FieldPredicateClosure : Prop := ∀ (A : ConjugateIntegralOrder) ρ (M : Matrix (Fin ρ) (Fin ρ) ℂ), M.det ≠ 0 → let transfer_definable_iff_from_distinguished_model := fun τ : ProductFieldAutomorphism => ∑ i, Real.log ‖τ ∘ fun j => M i j‖ - Real.log ‖τ M.det‖
  Integrable transfer_definable_iff_from_distinguished_model A.P ∧ (∀ τ, - Real.log ρ.factorial ≤ transfer_definable_iff_from_distinguished_model τ) ∧ ∫ τ, transfer_definable_iff_from_distinguished_model τ ∂A.P ≤ ∑ i, A.h fun j => M i j
def field_valuation_condition_2 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (A : ConjugateIntegralOrder) (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι), ContainsSpecialLinear_1 p s → ∃ (c : ℕ) (g : PadicComplexValuation ι) (ρ : ℕ → ℕ) (β : ∀ e, Fin (ρ e) → PadicComplexValuation ι), g ∉ p ∧
  (∀ e, 0 < ρ e ∧ ρ e ≤ c * (e + 1) ^ r ∧ compatible_level_coordinates (β e) (period_solution_locus p) ∧ ∀ y ∈ period_solution_locus p, eval y g ≠ 0 → ev s y ≠ 0 ∧ (ev (β e) y ≠ 0 → A.h (ev (β e) y) ≤ (e + c) * A.h (ev s y) + c)) ∧
  ∀ (B : RootCorootAxioms p) (u : ℕ), Sub B (map_aeval_eq_zero_of_ker_le p s ^ u) → ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ e : ℕ in atTop, ∀ j : ℕ, (u * j : ℝ) ≤ ε * e →
    (Module.finrank ℂ ↥(B ^ j * map_aeval_eq_zero_of_ker_le p (β e)) : ℝ) ≤ (1 + 2 ^ r * ε) * ρ e
def mollify_support_and_fderiv {ρ n n' : ℕ} (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (a : Fin n → Fin 2 → ℂ) (β : Fin n → Fin ρ → ℂ) (β' : Fin n' → Fin ρ → ℂ) (c : Fin n' → Fin 2) : ℂ :=
  (Matrix.of fun i k : Fin ρ × Fin 2 => (e i).elim (fun i => β i k.1 * a i k.2) fun j => if k.2 = c j then β' j k.1 else 0).det
def continuous_extension_condition : Prop := ∀ (A : ConjugateIntegralOrder) ρ n n' (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') a β β' (b : Fin n' → Fin 2 → ℂ) (Δ : ℂ), Δ ≠ 0 → (∀ j, b j ≠ 0) →
  (∀ c, mollify_support_and_fderiv e a β β' c = Δ * ∏ j, b j (c j)) → ∑ j, A.h (b j) ≤ ∑ i, (A.h (a i) + A.h (β i)) + ∑ j, A.h (β' j) + Real.log (2 * ρ).factorial
def continuous_embedding_condition : Prop := ∀ (X : Type) ρ (β : X → Fin ρ → ℂ) (l : X → Fin 2 → ℂ) (S S' : Set X), (∀ x, l x 0 ≠ 0) → let V := Submodule.span ℂ (Set.range fun (k : Fin ρ × Fin 2) x => β x k.1 * l x k.2)
  (∀ f ∈ V, (∀ x ∈ S, f x = 0) → f = 0) → (∀ a : Fin ρ → ℂ, (∀ y ∈ S', ∑ k, a k * β y k = 0) → a = 0) →
  ∃ (n n' : ℕ) (e : Fin ρ × Fin 2 ≃ Fin n ⊕ Fin n') (x : Fin n → X) (y : Fin n' → X) (Δ : ℂ), n = Module.finrank ℂ V ∧ (∀ i, x i ∈ S) ∧ (∀ j, y j ∈ S') ∧ Δ ≠ 0 ∧
    ∀ c, mollify_support_and_fderiv e (fun i => ![l (x i) 1, - l (x i) 0]) (β ∘ x) (β ∘ y) c = Δ * ∏ j, l (y j) (c j)
def continuous_extension_condition_3 : Prop := intermediate_field_continuity → intermediate_field_continuity_condition_4 → automorphism_height_estimates → field_valuation_condition_2 → continuous_extension_condition → continuous_embedding_condition → modular_matrix_condition_4
def continuous_restriction_condition : Prop := ∀ (κ : Type) [Fintype κ] ρ (a : Fin ρ → κ → ℂ), (∀ i, a i ≠ 0) → ∃ ζ : κ → ℂ, (∀ k, ‖ζ k‖ = 1) ∧ (∀ i, ∑ k, ζ k * a i k ≠ 0) ∧
  ∑ i, Real.log ‖a i‖ ≤ ∑ i, Real.log ‖∑ k, ζ k * a i k‖ + ρ * Fintype.card κ
def field_continuity_condition : Prop := exponent_relation_of_polynomial_vanishing → continuous_restriction_condition → signed_level_compact_cover_criterion
def intermediate_field_continuity_13 : Prop := intermediate_field_continuity → intermediate_field_continuity_condition_4 → automorphism_height_estimates → FieldPredicateClosure → field_valuation_condition_2 → signed_level_compact_cover_criterion → number_field_absolute_value_condition_81
def intermediate_field_continuity_condition : Prop := intermediate_field_continuity → automorphism_height_estimates → number_field_absolute_value_condition_81 → general_type_finite_sup_condition
def intermediate_field_topology_condition : Prop := ∀ r (ν : Measure (Fin r → ℂ)) c, ReductionCompatible ν c → ∃ (T : ℕ → Finset (Fin r → ℂ)) (w : ℕ → (Fin r → ℂ) → NNReal),
  (∀ n, ∀ t ∈ T n, (∀ τ : ProductFieldAutomorphism, τ ∘ t ∈ T n ∧ w n (τ ∘ t) = w n t) ∧ ∀ i, ∃ a : ℤ, t i ^ (n + 1) = 2 ^ a) ∧
  (∀ δ > 0, ∀ᶠ n in atTop, ∑ t ∈ T n, w n t * ∑ i, |Real.log ‖t i‖| ≤ c + δ) ∧ ∀ φ : (Fin r → ℂ) → ℝ, (∃ b, ∀ t, |φ t| ≤ b) → (∀ᵐ t ∂ν, ContinuousAt φ t) →
    Tendsto (fun n => ∑ t ∈ T n, w n t * φ t) atTop (𝓝 (∫ t, φ t ∂ν))
def intermediate_field_continuity_condition_2 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (q : Fin (r + 1) → PadicComplexValuation ι) δ ν c (m : NatBoundIndex ι), ContainsSpecialLinear_1 p q → has_hilbert_growth (map_aeval_eq_zero_of_ker_le p q) r δ → ReductionCompatible ν c → (∀ τ, measure_valuation_compatibility (transport_ideal τ p) (exists_ring_maps_with_nilpotent_images τ q) ν δ (m τ)) →
  ∀ g ∉ p, (∀ τ, m τ (period_solution_locus (transport_ideal τ p))ᶜ = 0 ∧ m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0) ∧ ∃ (Y : ℕ → Finset (ι → ℂ)) (w : ℕ → (ι → ℂ) → NNReal),
    (∀ n, ∀ y ∈ Y n, y ∈ period_solution_locus p ∧ eval y g ≠ 0) ∧ Tendsto (fun n => ∑ y ∈ Y n, (w n y : ℝ)) atTop (𝓝 1) ∧
    (∀ A : ConjugateIntegralOrder, ∀ δ > 0, ∀ᶠ n in atTop, ∑ y ∈ Y n, w n y * A.h (ev q y) ≤ c + δ) ∧
    ∀ (ψ : bounded_correction_condition ι) (τ : ProductFieldAutomorphism), Tendsto (fun n => ∑ y ∈ Y n, w n y * ψ.at τ (τ ∘ y)) atTop (𝓝 (∫ z, ψ.at τ z ∂m τ))
def continuous_field_map_condition_1 : Prop := eval_zero_set_volume_zero → intermediate_field_continuity → automorphism_height_estimates → ideal_transport_properties → polynomial_identity_condition_1 → measure_and_integral_fiber_counting_formula → intermediate_field_topology_condition → intermediate_field_continuity_condition_2
def continuous_embedding_condition_1 : Prop := intermediate_field_continuity → intermediate_field_continuity_condition_2 → number_field_absolute_value_condition_70
end Ana_100.A
