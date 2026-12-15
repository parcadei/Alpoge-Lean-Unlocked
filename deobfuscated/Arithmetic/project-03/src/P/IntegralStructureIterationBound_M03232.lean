module
public import P.HeightBoundOfDegreewiseEstimate_M32888
public import P.InfinitePlaceApplyNatCast_M20018

@[expose] public section

noncomputable section

open NumberField AbcStatement_1
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1

private theorem integral_structure_matrix_sum {m n : ℕ} {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {α : Type} {f : Fin n → K} {P : α → Fin n → F} {B : ℝ} (hB : 0 ≤ B)
    (h : integral_structure_matrices F m f B) (hP : ∀ i a, ht (P i a) ≤ B) :
    integral_structure_matrices F m (fun i => ∑ a, P i a • f a)
      ((Real.log ((n : ℝ) ^ m) + (n : ℝ) ^ m * (m + 1)) * (B + 1)) := by
  have hl : 0 ≤ Real.log ((n : ℝ) ^ m) := by exact_mod_cast Real.log_natCast_nonneg (n ^ m)
  obtain ⟨M, b, hb, hT⟩ := h
  choose T h_loc_17789 h_loc_17865 using hT
  refine ⟨M, b, hb, fun τ => ⟨fun j => ∑ σ : Fin m → Fin n, (∏ i, P (τ i) (σ i)) * T σ j, fun j => ?_, ?_⟩⟩
  · refine (hei_108 _ _).trans ?_
    have hσ : ∀ σ : Fin m → Fin n, ht ((∏ i, P (τ i) (σ i)) * T σ j) ≤ (m + 1) * B := by
      intro σ
      have := (hei_105 Finset.univ fun i => P (τ i) (σ i)).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hP (τ i) (σ i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith [height_mul_le_2 (∏ i, P (τ i) (σ i)) (T σ j), h_loc_17789 σ j]
    have := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hσ σ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow] at this ⊢
    have h0 : 0 ≤ (n : ℝ) ^ m * (m + 1) := by positivity
    nlinarith [mul_nonneg hl hB, mul_nonneg h0 hB]
  · have hs : ∀ σ : Fin m → Fin n,
        ∏ i, P (τ i) (σ i) • f (σ i) = (∏ i, P (τ i) (σ i)) • ∏ i, f (σ i) := by
      intro σ
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, hs, h_loc_17865, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm

private theorem log_pow_add_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b m n : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b) :
    Real.log ((n : ℝ) ^ m) + (n : ℝ) ^ m * (m + 1) ≤ (G^[i + 5] b : ℕ) := by
  have h1 : n ^ m ≤ G^[i + 2] b := hG.up (hG.pow_le_span_bounded_monomials hn hm) (by omega)
  have h2 : m + 2 ≤ G^[i + 2] b := hG.step_succ_le_step (hG.step_succ_le_step hm)
  have h3 : n ^ m * (m + 2) ≤ G^[i + 5] b := hG.up (hG.mat_101 h1 h2) (by omega)
  have h4 : ((n ^ m * (m + 2) : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by exact_mod_cast h3
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ m := by positivity
  have exh_100 : Real.log ((n : ℝ) ^ m) ≤ (n : ℝ) ^ m := Real.log_le_self hpos
  push_cast at h4
  nlinarith

theorem integral_structure_matrices.integral_structure_iteration_bound {G : ℕ → ℕ} (hG : Num_100 G) {i b m n : ℕ} {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {α : Type} {f : Fin n → K} {P : α → Fin n → F} {B : ℝ} (h : integral_structure_matrices F m f B) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (hB : 0 ≤ B) (hP : ∀ j a, ht (P j a) ≤ B) :
    integral_structure_matrices F m (fun j => ∑ a, P j a • f a) ((G^[i + 5] b : ℕ) * (B + 1)) :=
  (integral_structure_matrix_sum hB h hP).mono
    (mul_le_mul_of_nonneg_right (log_pow_add_le_iterate hG hm hn) (by linarith))

end w_arith.scalar_extension_condition_1
