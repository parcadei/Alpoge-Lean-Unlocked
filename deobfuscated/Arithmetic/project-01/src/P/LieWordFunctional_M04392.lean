import P.IteratedIdealBounds_M43741

set_option autoImplicit false
noncomputable section
namespace Ana_100.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open DynamicalSetting_1
def coordinate_relation_set {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → PeriodGrowthBounds d) (z : ∀ i, (C i).κ → Ω) : Set (PadicComplexValuation (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def Mie_100 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → PeriodGrowthBounds d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def continuous_measure_condition_3 : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → PeriodGrowthBounds d) (o : ∀ i, (C i).κ) (g : PadicComplexValuation (Σ i, (C i).κ)), ∃ (g' : PadicComplexValuation (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def measure_continuity_condition_2 : Prop := tagged_matrix_family_condition fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), projective_point_field_condition A C y → projective_point_field_condition A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → coordinate_relation_set C z = coordinate_relation_set C y → projective_point_field_condition A C y → projective_point_field_condition A C z) ∧ (∀ i, projective_point_field_condition A C y ↔ projective_point_field_condition A C (Function.update y i (Mie_100 C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (projective_point_field_condition A C y ↔ ∀ i, (C i).FermionicVacuumRelations (x i))
def integral_growth_condition_2 : Prop := tagged_matrix_family_condition fun A I _ _ _ _ _ C y => let WeightedIrreducibilityBounds := fun S : Set I => projective_point_field_condition A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators (y i)
  ∀ S T, WeightedIrreducibilityBounds S → WeightedIrreducibilityBounds T → (NaturalScalarFamilyCondition (R (S ∩ T)) (R S) ∨ ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (R (S ∪ T)) = ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (R S) + ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (R T)) → WeightedIrreducibilityBounds (S ∪ T)
def local_measure_condition_6 : Prop := tagged_matrix_family_condition fun A _ _ _ _ _ _ C y => ∀ n > 0, coordinate_relation_set C (Mie_100 C n y) = coordinate_relation_set C y → projective_point_field_condition A C y
def smooth_kernel_condition_1 : Prop := tagged_matrix_family_condition fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, coordinate_relation_set C (Mie_100 C (a + n) y) = coordinate_relation_set C z) →
  NaturalScalarFamilyCondition (⋃ i ∈ S, ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators (z i)) (⋃ i, ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators (z i)) → (projective_point_field_condition A (fun i : S => C i) fun i => y i) → projective_point_field_condition A C y
theorem finite_field_bound_of_measure_conditions (a : measure_continuity_condition_2) (b : integral_growth_condition_2) (c : local_measure_condition_6) (e : smooth_kernel_condition_1) : continuous_extension_condition_2 := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def measure_continuity_condition_5 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : ProjectiveEndomorphismData k N d) Y, ProperIntegralVariety Y → ∃ (f' : ProjectiveEndomorphismData ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.cont_diff_at_complex_linear_apply (j ∘ x) = j ∘ f.cont_diff_at_complex_linear_apply x) ∧ ProperIntegralVariety Y' ∧ (∀ P, point_set_relation P Y → point_set_relation ((j ∘ ·) '' P) Y') ∧ (point_set_relation f'.card_le_degree_pow Y' → point_set_relation f.card_le_degree_pow Y)
def polynomial_filtration_of_measure_continuity : Prop := measure_continuity_condition_5 → polynomial_filtration_condition_2
end Ana_100.A
