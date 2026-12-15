module
public import P.ValuationLeIffInvMulMemComap_M19231
public import P.ExistsSubmatrixLeftInverse_M13977

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement_1
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {i b : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ}

theorem exists_bounded_matrix_representation (hG : Num_100 G) {ι : Type} [Finite ι] {m : ℕ} {A : Matrix ι (Fin m) F}
    (hm : m ≤ G^[i] b) (hA : LinearIndependent F A.col) (hsize : ∀ e a, (field_weight_filtration F J).size (A e a) ≤ G^[i] b) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
      ∀ a c, (field_weight_filtration F J).size (M a c) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := exists_of_independent_powers_and_det A hA
  set B := A.submatrix I id
  have dif_105 : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  have hcard : Nat.card (Fin m) ≤ G^[i] b := hG.card_fin_le_iterate hm
  have hB : ∀ k l, (field_weight_filtration F J).size (B k l) ≤ G^[i] b := fun k l => hsize _ _
  refine ⟨I, B⁻¹, B.nonsing_inv_mul dif_105, fun a c => ?_⟩
  have hM : B⁻¹ a c = B.adjugate a c / B.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hM]
  refine (size_div_le _ _).trans (hG.up (hG.lev_100 ?_ ?_) (show i + 3 + 1 ≤ i + 5 by omega))
  · exact (field_weight_filtration F J).adjugate_entry_bound hG hcard hB a c
  · exact (field_weight_filtration F J).valuation_det_le_mul_prod hG hcard hB

theorem exists_bounded_common_denominator (hG : Num_100 G) {α : Type} [Finite α] (y : α → F) (hd : finrank ℚ F ≤ G^[i] b)
    (hα : Nat.card α ≤ G^[i] b) (hy : ∀ a, (field_weight_filtration F J).size (y a) ≤ G^[i] b) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (G^[i + 5] b : ℕ) * max 1 J ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) a, l.valuation F (N * y a) ≤ 1) ∧
      ∀ (v : InfinitePlace F) a, v (y a) ≤ N := by
  classical
  let := Fintype.ofFinite α
  have hs : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  have hH : (0 : ℝ) ≤ (G^[i] b : ℕ) * max 1 J := by positivity
  obtain ⟨N, hN, exh_100, com_102, hinf⟩ :=
    exists_small_height_element y hH fun a => field_size_le_iff.mp (hy a)
  refine ⟨N, hN, exh_100.trans ?_, com_102, hinf⟩
  have hc : Fintype.card α + 1 ≤ G^[i + 1] b := hG.step_succ_le_step (by rwa [← Nat.card_eq_fintype_card])
  have h1 : finrank ℚ F * (Fintype.card α + 1) ≤ G^[i + 2] b := hG.mat_101 (hG.up hd (by omega)) hc
  have h2 : finrank ℚ F * (Fintype.card α + 1) * G^[i] b ≤ G^[i + 3] b :=
    hG.mat_101 h1 (hG.up le_rfl (by omega))
  have hK : ((finrank ℚ F * (Fintype.card α + 1) * G^[i] b + 1 : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by
    exact_mod_cast hG.up (hG.step_succ_le_step h2) (by omega)
  push_cast at hK
  calc _ ≤ ((finrank ℚ F : ℝ) * (Fintype.card α + 1) * (G^[i] b : ℕ) + 1) * max 1 J := by nlinarith
    _ ≤ (G^[i + 5] b : ℕ) * max 1 J := mul_le_mul_of_nonneg_right hK (by linarith)

end w_arith.scalar_extension_condition_1
