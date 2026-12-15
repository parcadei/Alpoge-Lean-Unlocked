module
public import P.InvariantSiegelFamilyComparison_M07382

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.ArithmeticIntegration_2

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_pair_shift (w : FlatUltrafilterModel L) {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (X x) = w.galois_translate 1 (X x) (fun o => u * w.conjugate_integer_family 1 (X y) o) ∧
      ∀ γ, γ ≠ x → prime_power_lift_condition_reindex g (X γ) = X γ := by
  let Z : characteristic_locus → (∀ γ : {γ // γ ≠ x}, mem_of_coordinate_extension w.D (Alg_100 γ)) := fun o γ => X γ o
  have hsplit : siegel_uniformization_1 (exi_114 (X x) Z) := siegel_uniformization_comp_equiv hX (Equiv.piSplitAt x fun γ => mem_of_coordinate_extension w.D (Alg_100 γ))
  obtain ⟨h_loc_12542, -, hind⟩ := uniform_pair_iff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, mem_of_coordinate_extension w.D (Alg_100 γ)) → mem_of_coordinate_extension w.D (Alg_100 x) ≃ mem_of_coordinate_extension w.D (Alg_100 x) := fun z =>
    Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (Alg_100 x) (u * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_reindex_of_indep h_loc_12542 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem siegel_uniformization_apply (w : FlatUltrafilterModel L) {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 fun o γ => X γ o) (x : ν) : siegel_uniformization_1 (X x) :=
  (uniform_pair_iff.1 (siegel_uniformization_comp_equiv hX (Equiv.piSplitAt x fun γ => mem_of_coordinate_extension w.D (Alg_100 γ)))).1

theorem prime_local_test_smul {w : FlatUltrafilterModel L} (g : residue_coordinate_space) (y : w.W.M.F) : isi_100 (g • y) = isi_100 y := by
  have h := bilinear_form_smul_invariant_1 g y y
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 h

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.ArithmeticIntegration_2
