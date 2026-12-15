import P.PadicComplexValuation_M58199
import P.Closed_M45727

set_option autoImplicit false
noncomputable section
namespace Ana_100.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def universal_height_condition (P : ∀ (_ : ConjugateIntegralOrder) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (PadicComplexValuation ι) → ℕ → ∀ C : I → PeriodGrowthBounds d, (∀ i, (C i).κ → PadicComplexValuation ι) → Prop) : Prop :=
  ∀ (A : ConjugateIntegralOrder) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (PadicComplexValuation ι)) r (C : I → PeriodGrowthBounds d) s, RelationTerm p r → power_series_evaluation_condition p C s → (cont_diff_at_smul_fderiv_apply A p C s).NeBot → P A p r C s
def complex_family_condition : Prop := universal_height_condition fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), ContainsSpecialLinear_1 p (exists_ring_model_of_product_independence (C ∘ f) (fun i => s (f i)) 0) →
  cont_diff_at_smul_fderiv_apply A p (C ∘ f) (fun i => s (f i)) = cont_diff_at_smul_fderiv_apply A p C s
def SiegelDomainConditions : Prop := universal_height_condition fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, ContainsSpecialLinear_1 p (exists_ring_model_of_product_independence C s 0) → has_hilbert_growth (map_aeval_eq_zero_of_ker_le p (exists_ring_model_of_product_independence C s 0)) r δ → ReductionCompatible ν c →
  ∃ μ, ideal_filter_condition A p (cont_diff_at_smul_fderiv_apply A p C s) μ ∧ ∀ᵐ τ ∂A.P, measure_compatibility p C s τ ν δ (μ τ)
def intermediate_field_continuity_condition_3 : Prop := uniform_analytic_principle fun ι _ p _ => ∀ (A : ConjugateIntegralOrder) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → ideal_filter_condition A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → PadicComplexValuation ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → valued_derivation_condition_1 A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → ideal_filter_condition A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (exists_ring_maps_with_nilpotent_images τ a) z) = μ' τ
def parametric_polynomial_field_continuity : Prop := ∀ (A : ConjugateIntegralOrder) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → PadicComplexValuation ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (PadicComplexValuation ι), p.IsPrime →
  complex_ideal_condition_1 c p → (∃ᶠ y in gen p, A.h (ev (vanishing_of_homogeneous_saturation ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def theta_locus_cardinality_criterion : Prop := universal_height_condition fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (PadicComplexValuation ι)) (μ' : ℕ → NatBoundIndex ι) (D : ℕ → ProductFieldAutomorphism → ℝ≥0∞),
  ContainsSpecialLinear_1 p (exists_ring_model_of_product_independence C s 0) → ideal_filter_condition A p (cont_diff_at_smul_fderiv_apply A p C s) μ → is_admissible_height_set Sᶜ → (∀ g ∉ p, is_admissible_height_set {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ complex_ideal_condition_1 c (p' n) ∧ (cont_diff_at_smul_fderiv_apply A (p' n) C s).NeBot ∧ ideal_filter_condition A (p' n) (cont_diff_at_smul_fderiv_apply A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, mul_volume_ball_le_lintegral_of_circle_average (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => mul_volume_ball_le_lintegral_of_circle_average (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def NaturalScalarFamilyCondition {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def continuous_extension_condition_2 : Prop := ∀ (A : ConjugateIntegralOrder) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → PeriodGrowthBounds d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ (y i)) → let WeightedIrreducibilityBounds := fun S : Set I => projective_point_field_condition A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : PadicComplexValuation (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), projective_point_field_condition A C y → projective_point_field_condition A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → projective_point_field_condition A C y → projective_point_field_condition A C z) ∧ (∀ i, projective_point_field_condition A C y ↔ projective_point_field_condition A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, WeightedIrreducibilityBounds S → WeightedIrreducibilityBounds T → NaturalScalarFamilyCondition (R (S ∩ T)) (R S) → WeightedIrreducibilityBounds (S ∪ T)) ∧ (∀ S T, WeightedIrreducibilityBounds S → WeightedIrreducibilityBounds T → ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (R (S ∪ T)) = ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (R S) + ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (R T) → WeightedIrreducibilityBounds (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (projective_point_field_condition A C y ↔ ∀ i, (C i).FermionicVacuumRelations (x i))) ∧ (∀ n > 0, J (F n y) = J y → projective_point_field_condition A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → NaturalScalarFamilyCondition (⋃ i ∈ S, ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators (z i)) (⋃ i, ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators (z i)) → WeightedIrreducibilityBounds S → projective_point_field_condition A C y
open DynamicalSetting_1
abbrev common_zero_iff_of_span_eq {M D : ℕ} (θ : ProjectiveEndomorphismData ℂ M D) : PeriodGrowthBounds D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ _), fun _ _ => (bot_le : ⊥ ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ _), fun x _ h => θ.common_zero_eq_zero x (congrFun h)⟩
def projective_order_condition (A : ConjugateIntegralOrder) {M D : ℕ} (θ : ProjectiveEndomorphismData ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, point_set_relation {x : Fin (M + 1) → ℂ | transfer_derivation_bounds A (common_zero_iff_of_span_eq θ) x < ε} S
def continuous_subfield_condition_2 : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y, 2 ≤ d → ProperIntegralVariety Y → projective_invariance f Y → point_set_relation f.card_le_degree_pow Y
def continuous_field_condition : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → PadicComplexValuation ι) (p : Ideal (PadicComplexValuation ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (PadicComplexValuation ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def continuous_field_extension_condition_4 : Prop := ∀ d (C : PeriodGrowthBounds d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : ProjectiveEndomorphismData ℂ M (d ^ j), ∀ x ∈ period_solution_locus C.J, θ.cont_diff_at_complex_linear_apply (x ∘ e) = (ev C.F)^[j] x ∘ e
def finite_family_element : Prop := ∀ A N d (f : ProjectiveEndomorphismData ℂ N d) Y, 2 ≤ d → ProperIntegralVariety Y → projective_order_condition A f Y → projective_invariance f Y
def polynomial_filtration_condition_2 : Prop := embedded_height_eq_normalized_log_height → period_comparison_family → finite_family_element → continuous_subfield_condition_2 → weierstrass_relation_1 ∧ uniform_bombieri_lang

end Ana_100.A
