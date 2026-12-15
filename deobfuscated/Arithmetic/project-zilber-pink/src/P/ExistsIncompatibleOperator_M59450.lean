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

private theorem exists_polynomial_coordinate_system {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → prime_residue_family) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.prime_residue_bounds Z z → R.DifferentialCoordinateSystem (Q Z z)) : R.DifferentialCoordinateSystem fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) → ∃ Z, R.prime_residue_bounds Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.DifferentialCoordinateSystem fun P => (∀ α, R.max_valuation_eq_pow_mul_max_valuation (y α : ℕ → ℝ)) →
      ∃ Z, R.prime_residue_bounds Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    UltrafilterScale.DifferentialCoordinateSystem.projective_point_condition_mono fun hy => by
      obtain ⟨Z, int_109, -⟩ := UltrafilterScale.exists_residue_family_realization (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ int_109).mono fun P hP => ⟨Z, int_109, hP⟩
  exact (UltrafilterScale.DifferentialCoordinateSystem.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem valuation_sequence_coordinate_system {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.valuation_sequence_condition_1 (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.DifferentialCoordinateSystem fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) →
      ∃ Z, R.prime_residue_bounds Z z ∧ S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.valuation_estimate_of_local_coordinates.K Z)) :=
    fun m => exists_polynomial_coordinate_system count m fun Z _ int_109 =>
      PrimeMatrixWeight.differential_coordinates_prime_weight (S := S) (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109)
  refine ((UltrafilterScale.DifferentialCoordinateSystem.all hm).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P hP => ?_
  intro σ _ Z z int_109 hz
  obtain ⟨hP, h_loc_2816⟩ := hP
  let e := Fintype.equivFin σ
  have h_loc_22377 : R.prime_residue_bounds (Z ∘ e.symm) (z ∘ e.symm) := int_109.comp e.symm.toEmbedding
  obtain ⟨Z₀, h_le_8020, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) h_loc_22377.2.1
  have h := S.valuation_estimate_of_local_coordinates.prime_weight_range_comp (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h_loc_22377) e (S.valuation_estimate_of_local_coordinates.prime_weight_range_congr h_loc_2816 h_le_8020 h_loc_22377 hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem exists_incompatible_operator {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.DifferentialCoordinateSystem fun P => ∀ (Z : Fin 2 → prime_residue_family) z, R.prime_residue_bounds Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.valuation_estimate_of_local_coordinates.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := exists_polynomial_coordinate_system count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.valuation_estimate_of_local_coordinates.K ![Z 0 + Z 1, Z 0])))
    fun Z z int_109 => UltrafilterScale.DifferentialCoordinateSystem.projective_point_condition_mono fun hz => PrimeMatrixWeight.differential_coordinates_prime_weight (S := S) (EquivariantCone.invariant_siegel_pair int_109 hz)
  refine (h2.eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P hP Z z int_109 hz blo_104 => ?_
  obtain ⟨Z₀, h_le_8020, hc⟩ := hP.1 z hz int_109.2.1
  exact S.valuation_estimate_of_local_coordinates.prime_weight_pair_add hP.2 h_le_8020 int_109 blo_104 (hc blo_104)

private theorem siegel_generator_step_of_specialization (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.DifferentialCoordinateSystem fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, PrimeMatrixWeight.BoundedSpecialization R w w' → S.valuation_estimate_of_local_coordinates.SiegelGeneratorStep (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.DifferentialCoordinateSystem fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) →
      ∃ Z, R.prime_residue_bounds Z z ∧ ∀ α γ : Fin m, α ≠ γ → PrimeMatrixWeight.BoundedSpecialization R (z α) (z γ) →
        S.valuation_estimate_of_local_coordinates.prime_residue_relation_2 (.fin P) (algebraic_relation_of_cofinite_specializations P) Z α γ :=
    fun m => exists_polynomial_coordinate_system count m fun Z z int_109 =>
      UltrafilterScale.DifferentialCoordinateSystem.all fun α => UltrafilterScale.DifferentialCoordinateSystem.all fun γ =>
      UltrafilterScale.DifferentialCoordinateSystem.projective_point_condition_mono fun eva_108 => UltrafilterScale.DifferentialCoordinateSystem.projective_point_condition_mono fun field_tower_derivation_property_of_uniformity => PrimeMatrixWeight.finite_place_measure_property hn int_109 eva_108 field_tower_derivation_property_of_uniformity
  refine (((UltrafilterScale.DifferentialCoordinateSystem.all hm).eve_100 UltrafilterScale.exists_local_affine_relation_system).eve_100 UltrafilterScale.eventual_factorization_system).mono fun P hP => ?_
  obtain ⟨⟨hP, h_loc_2816⟩, h_mem_156⟩ := hP
  intro w hw w' hw' field_tower_derivation_property_of_uniformity σ _ _ Z z α γ a eva_108 int_109 hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have h_loc_6732 : PrimeMatrixWeight.BoundedSpecialization R (z α) (z γ) := by rw [hα, hγ]; exact field_tower_derivation_property_of_uniformity
  let e := Fintype.equivFin σ
  have h_loc_22377 : R.prime_residue_bounds (Z ∘ e.symm) (z ∘ e.symm) := int_109.comp e.symm.toEmbedding
  obtain ⟨Z₀, h_le_8020, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) h_loc_22377.2.1
  have h_loc_16048 : PrimeMatrixWeight.BoundedSpecialization R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact h_loc_6732
  have h_ne_153 : e α ≠ e γ := e.injective.ne eva_108
  have h1 := S.valuation_estimate_of_local_coordinates.transition_condition_congr h_loc_2816 h_le_8020 h_loc_22377 h_ne_153 ⟨_, h_loc_16048.specialization_add_smul h_le_8020 h_ne_153 h_mem_156⟩ (hs _ _ h_ne_153 h_loc_16048)
  have h2 := S.valuation_estimate_of_local_coordinates.transition_condition_comp (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h_loc_22377) e eva_108 ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact h_loc_6732.specialization_add_smul int_109 eva_108 h_mem_156⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem lie_word_functional_of_index_bounds (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valuation_estimate_of_local_coordinates.Num_100 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, h_loc_22551, hlo_168⟩ := ((valuation_sequence_coordinate_system S count).eve_100
    ((exists_incompatible_operator S count).eve_100 (siegel_generator_step_of_specialization S hn count))).weighted_finset_estimate
  exact ⟨𝒢, h𝒢, h_loc_22551, hlo_168⟩
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
