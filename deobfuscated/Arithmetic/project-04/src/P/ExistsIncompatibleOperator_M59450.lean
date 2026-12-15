module

public import P.ExistsSubsetShiftOfNormLe_M59858
public import P.InvariantSiegelFamily_M63356
public import P.ScaledPairingSubQuadLe_M64188
import P.NegMulErrorBound_M01460

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

private theorem exists_prime_residue_bounds {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) :
    ∃ Z, R.prime_residue_bounds Z z :=
  (UltrafilterScale.exists_residue_family_realization (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem countable_coordinate_realization {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → prime_residue_family) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.prime_residue_bounds Z z → R.DifferentialCoordinateSystem (Q m Z z)) : R.DifferentialCoordinateSystem fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) → ∃ Z, R.prime_residue_bounds Z z ∧ Q m Z z P := by
  refine .all fun m => .exists_ball_differentiable_scaled_chart (Set.countable_pi fun _ => count) fun z _ => .projective_point_condition_mono fun hz => ?_
  obtain ⟨Z, int_109⟩ := exists_prime_residue_bounds hz
  exact (h m Z z int_109).mono fun P hP => ⟨Z, int_109, hP⟩

private theorem finite_coordinate_transfer {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → prime_residue_family) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) → ∃ Z, R.prime_residue_bounds Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z} (int_109 : R.prime_residue_bounds Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → prime_residue_family), R.prime_residue_bounds Z₀ (z ∘ e.symm) ∧ R.prime_residue_bounds (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, h_le_8020, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => int_109.2.1 _
  exact ⟨_, e, Z₀, h_le_8020, by simpa [Function.comp_def] using h_le_8020.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem valuation_sequence_coordinate_system : R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.valuation_sequence_condition_1 (.fin P) 𝔖 := by
  have encode_role_coordinates := countable_coordinate_realization count (Q := fun _ Z _ P => S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.K Z)))
    fun _ _ _ int_109 => PrimeMatrixWeight.differential_coordinates_prime_weight (.invariant_siegel_family_of_specialization int_109)
  refine (encode_role_coordinates.eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨h, hP⟩ σ _ Z z int_109 hz => ?_
  obtain ⟨m, e, Z₀, h_le_8020, h_loc_16244, clean⟩ := finite_coordinate_transfer h int_109 hz
  exact S.valuation_estimate_of_local_coordinates.prime_weight_range_congr hP h_loc_16244 int_109 (S.valuation_estimate_of_local_coordinates.prime_weight_range_comp (.invariant_siegel_family_of_specialization h_le_8020) e clean)

private theorem exists_incompatible_operator : R.DifferentialCoordinateSystem fun P => ∀ (Z : Fin 2 → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.valuation_estimate_of_local_coordinates.K ![Z 0 + Z 1, Z 0])) := by
  have encode_role_coordinates : R.DifferentialCoordinateSystem fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.prime_residue_bounds Z z ∧ S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .exists_ball_differentiable_scaled_chart (Set.countable_pi fun _ => count) fun z _ => .projective_point_condition_mono fun hz => .projective_point_condition_mono fun field_tower_derivation_property_of_uniformity => ?_
    obtain ⟨Z, int_109⟩ := exists_prime_residue_bounds hz
    exact (PrimeMatrixWeight.differential_coordinates_prime_weight (EquivariantCone.invariant_siegel_pair int_109 field_tower_derivation_property_of_uniformity)).mono fun P hP => ⟨Z, int_109, hP⟩
  refine (encode_role_coordinates.eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨h, hP⟩ Z z int_109 hz field_tower_derivation_property_of_uniformity => ?_
  obtain ⟨Z₀, h_le_8020, clean⟩ := h z hz int_109.2.1 field_tower_derivation_property_of_uniformity
  exact S.valuation_estimate_of_local_coordinates.prime_weight_pair_add hP h_le_8020 int_109 field_tower_derivation_property_of_uniformity clean

private theorem siegel_generator_step_of_specialization (hn : 0 < R.n) : R.DifferentialCoordinateSystem fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    PrimeMatrixWeight.BoundedSpecialization R w w' → S.valuation_estimate_of_local_coordinates.SiegelGeneratorStep (.fin P) 𝔖 w w' := by
  have encode_role_coordinates := countable_coordinate_realization count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → PrimeMatrixWeight.BoundedSpecialization R (z α) (z γ) →
      S.valuation_estimate_of_local_coordinates.prime_residue_relation_2 (.fin P) (algebraic_relation_of_cofinite_specializations P) Z α γ)
    fun _ _ _ int_109 => .all fun _ => .all fun _ => .projective_point_condition_mono fun eva_108 => .projective_point_condition_mono fun field_tower_derivation_property_of_uniformity => PrimeMatrixWeight.finite_place_measure_property hn int_109 eva_108 field_tower_derivation_property_of_uniformity
  refine (encode_role_coordinates.eve_100 UltrafilterScale.eventual_factorization_system).mono fun P ⟨h, exists_group_factorization⟩ w hw w' hw' field_tower_derivation_property_of_uniformity σ _ _ Z z α γ a eva_108 int_109 hα hγ com_108 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact com_108 δ h₁ h₂
  obtain ⟨m, e, Z₀, h_le_8020, h_loc_16244, step⟩ := finite_coordinate_transfer h int_109 hz
  have size := Exists.intro _ (field_tower_derivation_property_of_uniformity.specialization_add_smul h_loc_16244 eva_108 exists_group_factorization)
  exact S.valuation_estimate_of_local_coordinates.transition_condition_congr (UltrafilterScale.affine_relations_of_eventual_factorization exists_group_factorization) h_loc_16244 int_109 eva_108 size (S.valuation_estimate_of_local_coordinates.transition_condition_comp (.invariant_siegel_family_of_specialization h_le_8020) e eva_108
    size (step _ _ (e.injective.ne eva_108) (by simpa using field_tower_derivation_property_of_uniformity))) a ha

omit count in
theorem lie_word_functional_of_index_bounds (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valuation_estimate_of_local_coordinates.Num_100 𝔖 P := fun _ count =>
  ((S.valuation_sequence_coordinate_system count).eve_100 ((S.exists_incompatible_operator count).eve_100 (S.siegel_generator_step_of_specialization count hn))).weighted_finset_estimate
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
