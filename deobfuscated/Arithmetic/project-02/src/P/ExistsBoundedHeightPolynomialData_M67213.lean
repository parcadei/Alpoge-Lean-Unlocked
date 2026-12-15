import P.FinrankAdjoinLeCardOfGaloisLabels_M64002
import P.ArchimedeanHeightEstimate_M59038

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module AbcStatement_1
open Fintype (card)

namespace Data_1

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : Data_1 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem homogeneous_eval_den_ne_zero (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c)) (l : D.T) :
    aeval D.t (D.den l.1) * D.x l = aeval D.t (D.exists_exponential_counting_parameters l.1) ∧ aeval D.t (D.den l.1) ≠ 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have hx := D.coordinate_mul_den_eq_numerator l
  rw [D.aeval_homogeneous_normalization hD, D.aeval_homogeneous_normalization hN] at hx
  have hc : D.y D.b₀ ^ D.finrank_adjoin_le_card_of_galois_labels l.1 ≠ 0 := pow_ne_zero _ D.hb₀
  refine ⟨mul_left_cancel₀ hc (by linear_combination hx), fun h => l.2.2 ?_⟩
  rw [D.aeval_homogeneous_normalization hD, h, mul_zero]

theorem bounded_homogeneous_coordinate_relation (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : quot_of_size_height_bound G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded_1 g (D.p j k))
    (hf : ∀ i, Bounded_1 g (D.f i).1 ∧ Bounded_1 g (D.f i).2) (hι : card ι ≤ g) (exists_weighted_homogeneous_monic_relation : finrank ℚ F ≤ g)
    (l : D.T) : logHeight₁ (D.x l) ≤ g * G g * (1 + logHeight D.y) := by
  obtain ⟨hxt, h_loc_9617⟩ := D.homogeneous_eval_den_ne_zero hom l
  have hb := D.coordinate_bounded_of_ne_zero hg1 hp hf l.1 (D.indexed_coordinate_ne_zero l)
  have hq := hQ g F ι D.t (D.x l) ⟨_, _, hb.1, hb.2, h_loc_9617, hxt⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have has_matrix_derivative_at_ratio : (finrank ℚ F : ℝ) ≠ 0 := hd.ne'
  have global_bound_of_local_estimates : ∀ a, ht (D.t a) ≤ logHeight D.y / finrank ℚ F := fun a => by
    have h := archimedean_height_estimate_1 D.y a D.b₀
    rw [← D.normalized_coordinate_eq_div_1, log_height_eq_finrank_mul_height_1] at h
    rw [le_div_iff₀ hd]
    linarith
  have hsum : ∑ a, ht (D.t a) ≤ card ι * (logHeight D.y / finrank ℚ F) := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => global_bound_of_local_estimates a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH : 0 ≤ logHeight D.y := logHeight_nonneg _
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  have hc : (card ι : ℝ) * (logHeight D.y / finrank ℚ F) * finrank ℚ F = card ι * logHeight D.y := by
    rw [mul_assoc, div_mul_cancel₀ _ has_matrix_derivative_at_ratio]
  rw [log_height_eq_finrank_mul_height_1]
  calc (finrank ℚ F : ℝ) * ht (D.x l)
      ≤ finrank ℚ F * (G g * (1 + card ι * (logHeight D.y / finrank ℚ F))) := by
        refine mul_le_mul_of_nonneg_left (hq.trans ?_) hd.le
        exact mul_le_mul_of_nonneg_left (by linarith) hG
    _ = finrank ℚ F * G g + G g * card ι * logHeight D.y := by linear_combination (G g : ℝ) * hc
    _ ≤ g * G g + G g * g * logHeight D.y := by
        have h1 := mul_le_mul_of_nonneg_right hd' hG
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hι' hG) hH
        linarith
    _ = g * G g * (1 + logHeight D.y) := by ring

theorem exists_bounded_height_polynomial_data (hom : ∀ c, (D.exists_exponential_counting_parameters c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c) ∧ (D.den c).IsHomogeneous (D.finrank_adjoin_le_card_of_galois_labels c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : quot_of_size_height_bound G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded_1 g (D.p j k))
    (hf : ∀ i, Bounded_1 g (D.f i).1 ∧ Bounded_1 g (D.f i).2) (hι : card ι ≤ g) (exists_weighted_homogeneous_monic_relation : finrank ℚ F ≤ g) :
    ∑ l, logHeight₁ (D.x l) ≤ card D.T * (g * G g * (1 + logHeight D.y)) := by
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => D.bounded_homogeneous_coordinate_relation hom hQ hg1 hp hf hι exists_weighted_homogeneous_monic_relation l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem card_parameter_set_le_cube {g : ℕ} (hcard : card ι + card κ + card μ + card ν ≤ g) : card D.T ≤ (g + 1) ^ 3 := by
  have hι : card ι ≤ g := by omega
  have hκ : card κ ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  have hν : card ν ≤ g := by omega
  calc card D.T ≤ card (SmoothCoordinateFrame ι κ μ ν) := Fintype.card_le_of_injective (fun l : D.T => l.1) fun a b h => Subtype.ext h
    _ = card ι * card ι + (card κ * card μ * card ι + card ν) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    _ ≤ (g + 1) ^ 3 := by
        have h1 := Nat.mul_le_mul hι hι
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul hκ hμ) hι
        nlinarith

end Data_1

end w_arith.ExtensionMatrices.PolynomialHeight
