module
public import P.PairingResidueWeights_M05742
public import P.SimultaneousValuationWitnessEq_M41928
public import P.SubmodulePreorder_M44948
public import P.ConeOfNonnegativeFamily_M90789
public import P.ConstantRadiusFamilyEstimate_M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasureSeries
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}

theorem sum_smul_one_rows (u : Fin (r + 1) → witt_vector_ring p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem is_basis_update_row_one (i : Fin (r + 1)) (u : Fin (r + 1) → witt_vector_ring p) (hu : u i = 1) :
    IntegralDifferentialBasis ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i u) := by
  apply ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) i u
  rw [sum_smul_one_rows] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem constant_row_identity_weight (hξ : local_index_and_sum_pullback S U lam m ξ) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → witt_vector_ring p) (wed_100 : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i v) a = ξ Z 1 a ∧
      IntegralDifferentialBasis ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have h_loc_4694 : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) γ) := ⟨_, rfl⟩
      have hframe : IntegralDifferentialBasis M := by
        rw [hM]
        refine is_basis_update_row_one i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have h_loc_9611 : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have h_loc_20222 := hξ.2.finite_polynomial_system_estimate Z M a i γ 0 (v γ) h_loc_4694.symm int_109 hframe (fun m => by simp only [h_loc_9611, add_zero, le_refl])
      have h_loc_21243 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) x) =
          M.updateRow i (M i + ((p : witt_vector_ring p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne h_loc_4694,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [h_loc_21243]
      exact h_loc_20222.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) γ = v := by
    conv_rhs => rw [← sum_smul_one_rows v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), wed_100, one_smul]
  refine ⟨?_, is_basis_update_row_one i v wed_100⟩
  rw [← hv']
  exact key _ (by simp)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasureSeries
