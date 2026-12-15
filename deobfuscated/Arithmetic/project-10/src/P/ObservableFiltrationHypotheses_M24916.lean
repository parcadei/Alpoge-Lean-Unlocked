module

public import P.ExistsThresholdForLogBound_M45441
import P.PowUnit_M60539
import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixMethods
open weighted_atlas_transform int_102.Sub
variable {k : ℕ}

abbrev ObservableFiltrationHypotheses (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_observable_filtration (R : Fin k → ℕ) : Fintype.card (ObservableFiltrationHypotheses R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (ObservableFiltrationHypotheses R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * symmetric_power_matrix (exists_factorial_unit_threshold_of_std i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (ObservableFiltrationHypotheses R) := deriv_eq_sum_of_weighted_sum fun i => (z i.1).step (R i.1 - i.2)

theorem symmetric_power_adjugate_eq {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    cast_int_matrix K (trunc ℤ q e * symmetric_power_matrix g.adjugate e) = induced_rectangular_matrix (cast_int_matrix K g) q e := by
  have inv : symmetric_power_matrix g.adjugate e * symmetric_power_matrix g e = 1 := by
    rw [← symmetric_power_matrix_mul, Matrix.mul_adjugate, hg, one_smul, symmetric_power_matrix_one]
  have h_loc_20562 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), map_symmetric_power_matrix _ g] at h_loc_20562
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [induced_rectangular_matrix, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv h_loc_20562).symm)

variable (D : Data_1 M k) {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem rectangular_matrix_eq (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (e : ℕ) :
    cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e) = Matrix.of fun i j => induced_rectangular_matrix (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← symmetric_power_adjugate_eq (one i.1)]
  rfl

theorem degree_filtration_eq_matrix_image (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (e : ℕ) :
    D.map_111 e = (lam D.z D.R).exi_108 (cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e)) := by
  refine ext_apply_of_mem fun x => ?_
  simp only [D.rectangular_matrix_image_bound, rectangular_matrix_eq D hg one, Fin_101.mem_iinf_iff_1, mem_matrix_preimage_iff, exists_common_integral_basis, lam, mem_coordinate_product_iff, Sigma.forall]
  rfl

theorem map_top_cast_matrix (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons ≤ e) :
    (⊤ : M.Sub (Fin e)).map (cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.arithmetic_compatibility_of_three_comparisons, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [rectangular_matrix_eq D hg one]
  exact (distinct_transform_block_matrix D.g D.det D.exists_uniform_weight_relation (fun v => 2 * D.R v) e).1
end Field

theorem abs_coeff_mul_linear_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have exists_uniform_model_threshold : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem abs_coeff_mul_affine_pow_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact abs_coeff_mul_linear_le ih ha hb i

theorem abs_symmetric_power_matrix_le {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |symmetric_power_matrix g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := abs_coeff_mul_affine_pow_le (abs_coeff_mul_affine_pow_le one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open DenseRationalPlaceSystem hiding X
variable {A : DenseRationalPlaceSystem} (E : IntegralUnimodularTuple A k)

theorem abs_matrix_entry_le (v : Fin k) (i j : Fin 2) : |E.exists_factorial_unit_threshold_of_std v i j| ≤ E.H := by
  have le : (E.exists_factorial_unit_threshold_of_std v i j).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    simpa [h] using abs_matrix_entry_le E v i j
  simpa [zero] using E.one v

theorem cofactor_matrix_bound (e : ℕ) : rational_matrix_height_bound (cast_int_matrix ℚ (co E.exists_factorial_unit_threshold_of_std E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.exists_factorial_unit_threshold_of_std v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_matrix_entry_le E v _ _
  have int : |co E.exists_factorial_unit_threshold_of_std E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using abs_symmetric_power_matrix_le adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem lambda_generated_sublattice : A.GeneratedSublattice (lam E.z E.R) := generated_sublattice_product fun i => (E.fin i.1).2 _

theorem map_residue_lam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.map_105 P (E.z v)) E.R := derivative_sum_reduction P _

theorem sum_int_ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem local_weight_lam_eq_sum_neg (d : SubspaceDegree A) (ν : LocalDivisorSpaces A) : d.local_divisor_weight_1 ν (lam E.z E.R) = ∑ v, -d.local_divisor_weight ν (E.z v) := by
  rw [lam, d.local_weight_generated_sum ν fun i : ObservableFiltrationHypotheses E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.divisor_weight_eq_neg_sum ν (E.fin v) (E.int v), neg_neg, sum_int_ioc_eq_sum_range_reverse _ fun a => d.local_divisor_weight_1 ν ((E.z v).step a),
    Finset.sum_range]

end PrimeMatrixMethods
end Ari_102
