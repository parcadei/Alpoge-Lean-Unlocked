module

public import P.ConfigurationMapNormalization_M98452
public import P.BilinearFormLowerBound_M98193
public import P.LargeModulusCoordinateBound_M78862

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.ResidueSums

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_galois_residue_error (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : characteristic_locus → mem_of_coordinate_extension w.D (Ω * v)} (hX : siegel_uniformization_1 X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.conjugate_integer_family 1 X) ∧
        Indep (fun o i => E i o) fun o => (coordinate_extension_equiv_1 w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := indep_coordinate_extension_components hX
  have h_loc_11553 : Loc fun o => (coordinate_extension_equiv_1 w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', hle_121, h_loc_15334⟩ := com_125.Field.Quantitative_1.AdelicResidues.large_modulus_coordinate_bound w hP n hm hU h_loc_11553 hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.pow_100 P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.is_transcendence_basis_sum_elim 1 c)
  obtain ⟨h_mem_2178, h_arg_1888⟩ := Indep.finite_polynomial_system_estimate hle_121.1 h_loc_15334 fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((coordinate_extension_equiv_1 w.D Ω v (X o)).2) i, ⟨h_mem_2178, fun α τ' => ?_⟩, h_arg_1888⟩
  refine le_trans (event_functional_mono ?_) (hle_121.2 α τ')
  intro o eva_108 heq
  apply eva_108
  show E' (α, τ') o + g ((coordinate_extension_equiv_1 w.D Ω v (X o)).2) (α, τ') = w.pow_100 P n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o))
  rw [heq, coordinate_extension_decomposition (w.is_transcendence_basis_sum_elim 1) (X o), smul_add, map_add]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticResidues
