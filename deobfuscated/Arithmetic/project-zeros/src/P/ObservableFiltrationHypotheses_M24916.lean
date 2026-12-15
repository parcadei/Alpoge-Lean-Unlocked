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
  simp [ObservableFiltrationHypotheses, Fintype.card_sigma, Finset.mul_sum]

def co (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (ObservableFiltrationHypotheses R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * symmetric_power_matrix (exists_factorial_unit_threshold_of_std i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (ObservableFiltrationHypotheses R) := deriv_eq_sum_of_weighted_sum fun i => (z i.1).step (R i.1 - i.2)

private theorem cast_int_matrix_eq_map {ι κ : Type} (t : Matrix κ ι ℤ) : cast_int_matrix K t = t.map (Int.castRingHom K) := rfl

theorem symmetric_power_adjugate_eq {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    cast_int_matrix K (trunc ℤ q e * symmetric_power_matrix g.adjugate e) = induced_rectangular_matrix (cast_int_matrix K g) q e := by
  have hinv : (symmetric_power_matrix (cast_int_matrix K g) e)⁻¹ = cast_int_matrix K (symmetric_power_matrix g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [cast_int_matrix_eq_map, cast_int_matrix_eq_map, ← map_symmetric_power_matrix, ← Matrix.map_mul, ← symmetric_power_matrix_mul,
      Matrix.adjugate_mul, hg, one_smul, symmetric_power_matrix_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have h_loc_22376 : cast_int_matrix K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [cast_int_matrix, trunc]
  rw [induced_rectangular_matrix, hinv, cast_int_matrix_eq_map, Matrix.map_mul, ← cast_int_matrix_eq_map, ← cast_int_matrix_eq_map, h_loc_22376]

variable (D : Data_1 M k) {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem rectangular_matrix_eq (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (e : ℕ) :
    cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e) = Matrix.of fun i j => induced_rectangular_matrix (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← symmetric_power_adjugate_eq (one v)]
  rfl

theorem degree_filtration_eq_matrix_image (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) (e : ℕ) :
    D.map_111 e = (lam D.z D.R).exi_108 (cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).exi_108 (cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e))).1 ↔
      ∀ v, x ∈ ((exists_common_integral_basis (D.z v) (D.R v)).exi_108 (induced_rectangular_matrix (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [int_102.Sub.mem_matrix_preimage_iff, lam, exists_common_integral_basis, weighted_atlas_transform.mem_coordinate_product_iff, Sigma.forall, arithmeticAction_1, LinearMap.coe_mk,
      AddHom.coe_mk, rectangular_matrix_eq D hg one, Matrix.of_apply]
  rw [Data_1.rectangular_matrix_image_bound]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (exists_common_integral_basis (D.z w) (D.R w)).exi_108 (induced_rectangular_matrix (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem map_top_cast_matrix (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1) {e : ℕ} (he : 2 * D.arithmetic_compatibility_of_three_comparisons ≤ e) :
    (⊤ : M.Sub (Fin e)).map (cast_int_matrix K (co exists_factorial_unit_threshold_of_std D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (distinct_transform_block_matrix (M := M) D.g D.det D.exists_uniform_weight_relation (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (int_102.Sub.map · ⊤) (rectangular_matrix_eq D hg one _)
end Field

theorem abs_coeff_mul_linear_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem abs_coeff_mul_affine_pow_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact abs_coeff_mul_linear_le ih ha hb i

theorem abs_symmetric_power_matrix_le {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |symmetric_power_matrix g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := abs_coeff_mul_affine_pow_le (p := 1 * matrix_row_polynomial g 0 ^ (j : ℕ))
    (abs_coeff_mul_affine_pow_le (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open DenseRationalPlaceSystem hiding X
variable {A : DenseRationalPlaceSystem} (E : IntegralUnimodularTuple A k)
theorem abs_matrix_entry_le (v : Fin k) (i j : Fin 2) : |E.exists_factorial_unit_threshold_of_std v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem one_le_height_3 (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons] at hR
  by_contra! hH
  have hz : E.exists_factorial_unit_threshold_of_std 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using abs_matrix_entry_le E 0 i j
  simpa [hz] using E.one 0

theorem cofactor_matrix_bound (e : ℕ) : rational_matrix_height_bound (cast_int_matrix ℚ (co E.exists_factorial_unit_threshold_of_std E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := abs_symmetric_power_matrix_le (g := (E.exists_factorial_unit_threshold_of_std r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [abs_matrix_entry_le E r.1]) e
  have hint : |co E.exists_factorial_unit_threshold_of_std E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [cast_int_matrix] using (by exact_mod_cast hint : |((co E.exists_factorial_unit_threshold_of_std E.R e r j : ℤ) : ℝ)| ≤ _)

theorem lambda_generated_sublattice : A.GeneratedSublattice (lam E.z E.R) := generated_sublattice_product fun i => (E.fin i.1).2 _

theorem map_residue_lam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.map_105 P (E.z v)) E.R := by
  rw [lam, lam, derivative_sum_reduction]
  rfl

theorem sum_int_ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem local_weight_lam_eq_sum_neg (d : SubspaceDegree A) (ν : LocalDivisorSpaces A) : d.local_divisor_weight_1 ν (lam E.z E.R) = ∑ v, -d.local_divisor_weight ν (E.z v) := by
  rw [lam, d.local_weight_generated_sum ν (U := fun i : ObservableFiltrationHypotheses E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.divisor_weight_eq_neg_sum ν (E.fin v) (E.int v), neg_neg, sum_int_ioc_eq_sum_range_reverse (E.R v) fun a => d.local_divisor_weight_1 ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.local_divisor_weight_1 ν ((E.z v).step ((E.R v : ℝ) - j)))]

end PrimeMatrixMethods
end Ari_102
