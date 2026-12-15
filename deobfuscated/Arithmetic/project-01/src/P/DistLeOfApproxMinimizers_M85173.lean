import P.ResidueEntropyDistBound_M99098

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace finite_modular_transfer

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

theorem witt_matrix_uniformization (rule : SumPullbackCompatibility ζ ξ κ) {l : ℝ≥0} (one : local_index_bounded ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (hZ' : siegel_uniformization_1 fun ω α => Z' α ω) (hw : IntegralDifferentialBasis w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have approximation_neighborhood : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have eva_108 : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne eva_108 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IntegralDifferentialBasis (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ int_109 hw approximation_neighborhood, rule.sub Z' w i _ hZ' hw approximation_neighborhood, restrict]
  exact one Z Z' _ x.2 int_109 hZ' frame

theorem weight_zero_of_lifted_basis (rule : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (hY : siegel_uniformization_1 fun ω α => Y α ω) (hw : IntegralDifferentialBasis w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem dist_le_of_approx_minimizers (rule : SumPullbackCompatibility ζ ξ κ) {l : ℝ≥0} (one : local_index_bounded ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (a : σ × Fin n → ℝ≥0)
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (hZ' : siegel_uniformization_1 fun ω α => Z' α ω) (hw : IntegralDifferentialBasis w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, weight_zero_of_lifted_basis rule Z w int_109 hw, weight_zero_of_lifted_basis rule Z' w hZ' hw, MetricCone.dist_smul_smul]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ int_109 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ int_109 hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [MetricCone.dist_smul_smul]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (witt_matrix_uniformization rule one Z Z' w int_109 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end finite_modular_transfer

theorem modular_transfer_finite : finite_modular_transfer := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a int_109 hZ' hw
  exact finite_modular_transfer.dist_le_of_approx_minimizers rule one Z Z' w a int_109 hZ' hw

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
