module

public import P.SmallRangeSequence_M22798
public import P.SiegelUniformizationSwap_M73360
public import P.InvariantSiegelFamilyComparison_M07382
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_coordinate_uniformization (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : characteristic_locus → mem_of_coordinate_extension w.D q') (X : κ → characteristic_locus → mem_of_coordinate_extension w.D q)
    (hU : siegel_uniformization_1 (exi_114 Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    thi_100 (fun o => w.pow_100 P n (τ • w.conjugate_integer_family 1 (X k) o) ≠
      w.pow_100 P n (τ • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (X k) (fun o' => -w.conjugate_integer_family 1 Y o') o)) + w.pow_100 P n (τ • w.conjugate_integer_family 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : characteristic_locus → mem_of_coordinate_extension w.D q := w.galois_translate 1 (X k) (fun o' => -w.conjugate_integer_family 1 Y o') with hA
  obtain ⟨hY, h_finite_2, h_loc_10636⟩ := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.1 (siegel_uniformization_swap_1 w Y X hU)
  have h_loc_2316 : siegel_uniformization_1 A :=
    ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := fun k o => w.galois_translate 1 (X k) (fun o' => -w.conjugate_integer_family 1 Y o') o)).1 h_finite_2).1 k
  have h_loc_14655 : Indep A Y :=
    (h_loc_10636.mono (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl Y) (fun o o' h => congrFun h k)).symm
  have h_le_7119 : siegel_uniformization_1 (exi_114 A Y) := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.2 ⟨h_loc_2316, hY, h_loc_14655⟩
  have hw := com_125.Field.Quantitative_1.subspace_bound_condition.AdelicIntegration_4.conjugate_integer_matrix_product w h_le_7119 1
  have hlo_120 : w.galois_translate 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.conjugate_integer_family 1 Y o) = X k := by
    funext o j
    show (X k o + basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (-exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Y o))) j +
      basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (((1 : ℤ) : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Y o)) j = X k o j
    simp only [basis_coordinates_mod, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc thi_100 _ ≤ thi_100 (fun o => w.conjugate_integer_family 1 (w.galois_translate 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.conjugate_integer_family 1 Y o)) o ≠
        w.conjugate_integer_family 1 A o + ((1 : ℤ) : 𝓞 L) * w.conjugate_integer_family 1 Y o) := by
        refine Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o eva_108 heq => eva_108 ?_
        rw [hlo_120] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
