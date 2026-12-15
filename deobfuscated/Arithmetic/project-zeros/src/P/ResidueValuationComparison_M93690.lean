module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M79874
public import P.SimultaneousValuationWitnessEq_M41928
public import P.SubmodulePreorder_M44948
public import P.MapFieldElement_M13273
public import P.MatrixFactorZero_M50049
public import P.ExistsValuationComparisonFamily_M93186
public import P.ReduceLieEquation_M12329

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

theorem residue_valuation_comparison (hU : IsOpen U) (hUI : U ⊆ ima_100 p) {ξ : local_measure_index W (m + 1)}
    (hξ : local_index_and_sum_pullback S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) :
    theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => exists_valuation_comparison_family ι (lie_preservation_equations (α : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) 1 = ξ (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) (scalar_step_matrix r (1 : witt_vector_ring p)) (exi_102 (m + 1) c) := by
  have int_109 : siegel_uniformization_1 fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω := by
    have h := uniformization_of_basis_images (p := p) (ι := ι) (1 : fib_100 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) ω) =
        fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω := by
      funext ω l
      rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
    rwa [e] at h
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (α : Fin (r + 1)) (ω : characteristic_locus),
      exists_unique_power_series_lift ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) α =
        ∑ β, ((scalar_step_matrix r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * exists_valuation_comparison_family ι (lie_preservation_equations (β : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω := by
    intro α ω
    simp [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  have hE := witt_coefficient_submodule_membership.uniformization_int_smul int_109 ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have hle_121 : siegel_uniformization_1 fun ω (α : Fin (r + 1)) =>
      ∑ β, ((scalar_step_matrix r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * exists_valuation_comparison_family ι (lie_preservation_equations (β : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω := by
    convert hE using 1
    funext ω α
    exact (exists_ad_nilpotent_eigenvector_of_row_pairings α ω).symm
  have hframe : IntegralDifferentialBasis (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) α l).coeff 0) =
        fun α => Pi.basisFun (padic_matrix_set_transform p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold IntegralDifferentialBasis
    rw [e]
    exact (Pi.basisFun (padic_matrix_set_transform p) (Fin (r + 1))).linearIndependent
  have h_loc_21243 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) * (scalar_step_matrix r (1 : ℤ)).map (Int.cast : ℤ → witt_vector_ring p) =
      scalar_step_matrix r (1 : witt_vector_ring p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [scalar_step_matrix, Matrix.map_apply]
  have positive_matrix_family_data := hξ.2.pull (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m)) (scalar_step_matrix r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) (exi_102 (m + 1) c) int_109 hle_121 hframe
  unfold theta_signed_value
  rw [simultaneous_valuation_witness_eq S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => exists_unique_power_series_lift ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m) ω) α) (exi_102 (m + 1) c) hE,
    ← h_loc_21243]
  refine (congrArg (fun E : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1)) => ξ E 1 (exi_102 (m + 1) c))
    (funext fun α => funext fun ω => exists_ad_nilpotent_eigenvector_of_row_pairings α ω)).trans ?_
  convert positive_matrix_family_data using 1

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
