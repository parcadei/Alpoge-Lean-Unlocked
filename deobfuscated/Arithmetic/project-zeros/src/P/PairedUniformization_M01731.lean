module
public import P.BlockMatrixActionOutsideRange_M18455
public import P.FinsetSumMem_M63814

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.PrimeMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def residue_pair_coordinates {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def residue_pair_equiv (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := residue_pair_coordinates
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [residue_pair_coordinates]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [residue_pair_coordinates]

theorem paired_uniformization {N : ℕ} [NeZero N] {F₁ F₂ : characteristic_locus → σ → ZMod N} (h : siegel_uniformization_1 fun o => (F₁ o, F₂ o)) :
    siegel_uniformization_1 fun o => residue_pair_coordinates (F₁ o, F₂ o) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h (residue_pair_equiv N)

theorem paired_homogeneous_span_bound (S : DerivationEmbeddingInvariance D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α))
    {F₁ F₂ : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 fun o => (F₁ o, F₂ o)) :
    Cone.homogeneous_mem_span_of_degree_gt S n (fun x : σ × Fin 2 => A x.1) (fun o => residue_pair_coordinates (F₁ o, F₂ o)) =
      Cone.homogeneous_mem_span_of_degree_gt S n A F₁ ⊞₂ Cone.homogeneous_mem_span_of_degree_gt S n A F₂ := by
  have hG := paired_uniformization h
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun x o => residue_pair_coordinates (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, sum_filtration_increments S n (A x.1) (fun o => residue_pair_coordinates (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (com_125.Cone.cone_of_nonnegative_family S (hA x.1))
  rw [Cone.homogeneous_mem_span_of_degree_gt, h_arg_13434.sum_character_prod_type hu, com_125.Cone.Order.finset_sum_comm h_arg_13434 _ _ fun a _ i _ => hu (a, i), PrimeIndexedMeasures.sum_eq_pair_add_sum_erase]
  simp [Cone.homogeneous_mem_span_of_degree_gt, residue_pair_coordinates]

def binary_matrix_unit (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem homogeneous_span_eq (S : DerivationEmbeddingInvariance D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α))
    {F₁ F₂ : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 fun o => (F₁ o, F₂ o)) :
    Cone.homogeneous_mem_span_of_degree_gt S n A F₁ ⊞₂ Cone.homogeneous_mem_span_of_degree_gt S n A F₂ = Cone.homogeneous_mem_span_of_degree_gt S n A F₁ ⊞₂ Cone.homogeneous_mem_span_of_degree_gt S n A (fun o => F₁ o + F₂ o) := by
  have h' : siegel_uniformization_1 fun o => (F₁ o, F₁ o + F₂ o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← paired_homogeneous_span_bound S hA h, ← paired_homogeneous_span_bound S hA h',
    ← DiscreteScaleBounds.uniformization_matrix_action S hA (binary_matrix_unit (ZMod (p ^ n))) (paired_uniformization h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [binary_matrix_unit, residue_pair_coordinates, Fin.sum_univ_two]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.PrimeMeasure_1
