module
public import P.ObservableFiltrationHypotheses_M24916
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 weighted_atlas_transform PrimeMatrixMethods

variable {O : Type} [CommRing O] {k : ℕ}

def block_interpolation_matrix (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (ObservableFiltrationHypotheses R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * symmetric_power_matrix (exists_factorial_unit_threshold_of_std i.1).adjugate e) i.2 j

theorem trunc_mul_apply_1 {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem map_trunc_1 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem map_trunc_mul_apply {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← map_trunc_1 φ, ← Matrix.map_mul]
  rfl

theorem norm_coeff_mul_linear_le {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem norm_coeff_mul_affine_pow_le {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact norm_coeff_mul_linear_le ih ha hb m

theorem norm_symmetric_power_entry_le {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖symmetric_power_matrix g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := norm_coeff_mul_affine_pow_le (norm_coeff_mul_affine_pow_le h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem map_induced_rectangular_matrix_1 {K : Type} [Field K] (φ : O →+* K) (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (block_interpolation_matrix exists_factorial_unit_threshold_of_std R e).map φ = Matrix.of fun i j => induced_rectangular_matrix ((exists_factorial_unit_threshold_of_std i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((exists_factorial_unit_threshold_of_std i.1).map φ).det = 1 := by
    rw [show ((exists_factorial_unit_threshold_of_std i.1).map φ).det = φ (exists_factorial_unit_threshold_of_std i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (exists_factorial_unit_threshold_of_std i.1).adjugate.map φ = ((exists_factorial_unit_threshold_of_std i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : symmetric_power_matrix ((exists_factorial_unit_threshold_of_std i.1).map φ).adjugate e = (symmetric_power_matrix ((exists_factorial_unit_threshold_of_std i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← symmetric_power_matrix_mul, Matrix.mul_adjugate, hK, one_smul, symmetric_power_matrix_one]
  simp only [Matrix.map_apply, Matrix.of_apply, block_interpolation_matrix, induced_rectangular_matrix]
  rw [map_trunc_mul_apply, map_symmetric_power_matrix, hadj, hinv]

theorem degree_filtration_formula {K : Type} [Field K] {M : Fin_101.{0} K} (φ : O →+* K) (D : Data_1 M k)
    (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (exists_factorial_unit_threshold_of_std v).map φ) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (e : ℕ) : D.map_111 e = (lam D.z D.R).exi_108 ((block_interpolation_matrix exists_factorial_unit_threshold_of_std D.R e).map φ) := by
  have height_bihomogeneous_le : (block_interpolation_matrix exists_factorial_unit_threshold_of_std D.R e).map φ = Matrix.of fun i j => induced_rectangular_matrix (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [map_induced_rectangular_matrix_1 φ exists_factorial_unit_threshold_of_std one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [height_bihomogeneous_le, D.rectangular_matrix_image_bound]
  simp only [exists_common_integral_basis, lam, deriv_eq_sum_of_weighted_sum, Fin_101.comap_finite_infimum, int_102.Sub.matrix_pullback_comp]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (int_102.Sub.matrix_pullback_comp _ _ _).trans ((congrArg (fun t => int_102.Sub.exi_108 t _) ?_).trans
    (int_102.Sub.matrix_pullback_comp _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : ObservableFiltrationHypotheses D.R) (fun b hb => by simp [hb])]
  simp

theorem norm_interpolation_entry_le (σ : O →+* ℂ) (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (exists_factorial_unit_threshold_of_std v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : ObservableFiltrationHypotheses R) (j : Fin e) :
    ‖σ (block_interpolation_matrix exists_factorial_unit_threshold_of_std R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [block_interpolation_matrix]
  rw [map_trunc_mul_apply, map_symmetric_power_matrix, trunc_mul_apply_1]
  split_ifs with hi
  · refine norm_symmetric_power_entry_le (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem observable_coordinate_house_bound {L : Type} [Field L] [NumberField L] (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : ObservableFiltrationHypotheses R)
    (j : Fin e) : NumberField.house ((block_interpolation_matrix exists_factorial_unit_threshold_of_std R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact norm_interpolation_entry_le (τ.comp (algebraMap (𝓞 L) L)) exists_factorial_unit_threshold_of_std
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end com_125.Field
