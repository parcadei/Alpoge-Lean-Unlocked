module
public import P.MatrixFactor_M98314

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def partial_product {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma partial_product_zero {M : Type*} [Monoid M] (f : ℕ → M) : partial_product f 0 = 1 := by
  simp [partial_product]

private lemma ordered_product_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    partial_product f (n + 1) = f n * partial_product f n := by
  unfold partial_product
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma matrix_product_succ (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    partial_product T (i + 1) = partial_product (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [ordered_product_succ, partial_product_zero]
  | succ i ih => rw [ordered_product_succ, ih, ordered_product_succ, Matrix.mul_assoc]

private lemma exists_scalar_shifted_matrix_product (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * partial_product T i) = partial_product (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [partial_product_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [ordered_product_succ (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, ordered_product_succ, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma exists_scalar_product_adjugate (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • partial_product Y i = partial_product T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [partial_product_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := exists_scalar_shifted_matrix_product m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have adj_101 : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • partial_product Y (i + 1)
        = (T 0).det • (K • (Y i * partial_product T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [ordered_product_succ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = partial_product T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, matrix_product_succ, pow_succ', Matrix.mul_assoc (partial_product _ i) (T 0),
            ← Matrix.mul_assoc (T 0), adj_101]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma mul_eq_scalar_of_reverse {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have int_109 : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [int_109, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma scalar_ne_zero_of_det_ne_zero {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma torsion_condition_of_commuting_product {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (h_mem_1673 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : is_scalar_matrix (X ^ N)) :
    is_scalar_matrix (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := scalar_ne_zero_of_det_ne_zero (by rw [Matrix.det_pow]; exact pow_ne_zero _ h_mem_1673) hb
  have height_bound_prod : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← height_bound_prod, smul_smul, inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear, one_smul]⟩

private lemma matrix_product_det_ne_zero (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (partial_product T n).det ≠ 0 := by
  induction n with
  | zero => simp [partial_product_zero]
  | succ n ih => rw [ordered_product_succ, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem torsion_matrix_product_transfer (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (height_bound_prod : is_scalar_matrix (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : is_scalar_matrix ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    is_scalar_matrix (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change is_scalar_matrix (partial_product Y m) at height_bound_prod
  change is_scalar_matrix (partial_product T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with h_arg_4920
  obtain ⟨a, ha⟩ := height_bound_prod
  obtain ⟨c, hc⟩ := exists_scalar_product_adjugate m T Y k hrel m le_rfl
  have h_loc_24806 : partial_product T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have h_loc_13041 := matrix_product_det_ne_zero T hT m
  have weight_le : is_scalar_matrix ((B ^ m) ^ 6) :=
    torsion_condition_of_commuting_product 6 h_loc_13041 h_loc_24806
      (h_loc_24806.trans (mul_eq_scalar_of_reverse h_loc_13041 h_loc_24806).symm) hP
  have h_le_2249 : B.det ≠ 0 := by
    rw [h_arg_4920, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [h_arg_4920, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact torsion_condition_of_commuting_product (6 * m) h_le_2249 hBC
    (hBC.trans (mul_eq_scalar_of_reverse h_le_2249 hBC).symm) (by rw [pow_mul']; exact weight_le)

end Corollaries_1.SubspaceDegree
