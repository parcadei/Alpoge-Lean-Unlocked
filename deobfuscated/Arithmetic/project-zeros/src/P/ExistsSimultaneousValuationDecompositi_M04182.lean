module
public import P.IntegralLeTsumLeAddIntegral_M81282
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

def exists_simultaneous_valuation_decomposition {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem gaussian_affine_eq (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem summable_affine_gaussian_estimate (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [gaussian_affine_eq d c s _ hd hs]
  exact summable_shifted_gaussian_estimate (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def int_tuple_snoc_equiv (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem matrix_gaussian_snoc {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    exists_simultaneous_valuation_decomposition M s (int_tuple_snoc_equiv m (a, b)) =
      exists_simultaneous_valuation_decomposition (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have height_bihomogeneous_le : ∀ i : Fin m,
      (M *ᵥ fun l => ((int_tuple_snoc_equiv m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [int_tuple_snoc_equiv, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((int_tuple_snoc_equiv m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [int_tuple_snoc_equiv, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold exists_simultaneous_valuation_decomposition
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [height_bihomogeneous_le]
  ring_nf

theorem triangular_gaussian_sum_le {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (exists_simultaneous_valuation_decomposition M s) ∧
      ∑' z, exists_simultaneous_valuation_decomposition M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, exists_simultaneous_valuation_decomposition M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, exists_simultaneous_valuation_decomposition M s z = 1 := fun z => by simp [exists_simultaneous_valuation_decomposition]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', h_loc_20714, h_loc_3292⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have h_loc_17868 : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => summable_affine_gaussian_estimate d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have h_le_121 : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (h_loc_17868 a).2).2; linarith
    have h_le_1205 : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (h_loc_17868 a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ exists_simultaneous_valuation_decomposition M' s a := fun a => (Real.exp_pos _).le
    have log_height_linear_family : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => exists_simultaneous_valuation_decomposition M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (log_height_linear_family _ _)
    have hlo_133 : ∀ a, Summable fun b => F (a, b) := fun a => (h_loc_17868 a).1.mul_left (exists_simultaneous_valuation_decomposition M' s a)
    have h_loc_11181 : ∀ a, ∑' b, F (a, b) = exists_simultaneous_valuation_decomposition M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := exists_simultaneous_valuation_decomposition M' s a)
    have h_loc_9746 : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨hlo_133, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [h_loc_11181]; exact mul_nonneg (hg0 a) (tsum_nonneg (log_height_linear_family a))
      · rw [h_loc_11181]; exact mul_le_mul_of_nonneg_left (h_le_121 a) (hg0 a)
    have hcomp : exists_simultaneous_valuation_decomposition M s ∘ int_tuple_snoc_equiv m = F := funext fun p => matrix_gaussian_snoc M hM s p.1 p.2
    have hsum : Summable (exists_simultaneous_valuation_decomposition M s) := by
      rw [← (int_tuple_snoc_equiv m).summable_iff, hcomp]; exact h_loc_9746
    have h_loc_23726 : ∑' z, exists_simultaneous_valuation_decomposition M s z = ∑' a, exists_simultaneous_valuation_decomposition M' s a * ∑' b, h a b := by
      rw [← (int_tuple_snoc_equiv m).tsum_eq]
      change ∑' p, (exists_simultaneous_valuation_decomposition M s ∘ int_tuple_snoc_equiv m) p = _
      rw [hcomp, h_loc_9746.tsum_prod' hlo_133]
      exact tsum_congr h_loc_11181
    have hGH : Summable fun a => exists_simultaneous_valuation_decomposition M' s a * ∑' b, h a b := by
      simpa only [h_loc_11181] using ((summable_prod_of_nonneg hF0).mp h_loc_9746).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [h_loc_23726, Fin.prod_univ_castSucc]
      calc ∑' a, exists_simultaneous_valuation_decomposition M' s a * ∑' b, h a b ≤ ∑' a, exists_simultaneous_valuation_decomposition M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h_le_121 a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, exists_simultaneous_valuation_decomposition M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right h_loc_20714 (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [h_loc_23726, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, exists_simultaneous_valuation_decomposition M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (h_loc_3292 fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, exists_simultaneous_valuation_decomposition M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, exists_simultaneous_valuation_decomposition M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h_le_1205 a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem lower_triangular_gaussian_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, exists_simultaneous_valuation_decomposition M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, height_linear_forms_le, -⟩ := triangular_gaussian_sum_le hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans height_linear_forms_le

theorem exists_finite_gaussian_approximation {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, exists_simultaneous_valuation_decomposition M s z + δ := by
  obtain ⟨hsum, -, hei_109⟩ := triangular_gaussian_sum_le hs M hM hd
  have hlt : ∑' z, exists_simultaneous_valuation_decomposition M s z - δ < ∑' z, exists_simultaneous_valuation_decomposition M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, exists_simultaneous_valuation_decomposition M s z - δ < ∑ z ∈ t, exists_simultaneous_valuation_decomposition M s z := ht
  exact ⟨t, by have := hei_109 h1; linarith⟩

end ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags
