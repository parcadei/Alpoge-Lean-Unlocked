module

public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.GeneralPosition_M90956
public import P.Core_M38654

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open weighted_atlas_transform int_102.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem pow_dvd_linear_pow_coeff (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem pow_dvd_symmetric_power_entry (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ symmetric_power_matrix g e i j := by
  unfold symmetric_power_matrix matrix_row_polynomial
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (pow_dvd_linear_pow_coeff _ _ _ _)

theorem symmetric_power_matrix_lower_triangular (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : symmetric_power_matrix g e i j = 0 := by
  have hdvd := pow_dvd_symmetric_power_entry (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem triangular_action_entry (a c : A) (j i : Fin e) :
    symmetric_power_matrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [symmetric_power_matrix, matrix_row_polynomial]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def exists_eval_sub_eq_sum (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * symmetric_power_matrix !![1, a; 0, c] e

private theorem trunc_eq_select_cast {q : ℕ} (h : q ≤ e) : trunc A q e = complexity_select_option A (Fin.castLE h) := by
  ext j i
  simp only [trunc, complexity_select_option, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem trunc_mul_apply {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [trunc_eq_select_cast h, Matrix.mul_apply, complexity_select_option]

theorem binomial_matrix_entry {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    exists_eval_sub_eq_sum a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [exists_eval_sub_eq_sum, trunc_mul_apply h, triangular_action_entry]
  rfl

theorem cast_integer_evaluation_matrix {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    cast_int_matrix ℚ (exists_eval_sub_eq_sum (a : ℤ) c q e) = exists_eval_sub_eq_sum (a : ℚ) c q e := by
  ext j i
  simp [cast_int_matrix, binomial_matrix_entry h]

theorem power_dvd_symmetric_matrix_entry {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (exists_eval_sub_eq_sum a c q e * symmetric_power_matrix g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [exists_eval_sub_eq_sum, Matrix.mul_assoc, ← symmetric_power_matrix_mul, trunc_mul_apply h, ← hg]
  exact pow_dvd_symmetric_power_entry (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_le_of_entrywise_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (deriv_eq_sum_of_weighted_sum U).map t ≤ deriv_eq_sum_of_weighted_sum V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff V _).2 fun k => ?_
  simp only [binary_map_apply_eq_sum]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((mem_coordinate_product_iff U x).1 hx i))

def exists_nonzero_coeff_expansion (z : M.F) (R e : ℕ) : M.Sub (Fin e) := deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j)
def prime_ideal_extension_step (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (exists_nonzero_coeff_expansion z R e).map (symmetric_power_matrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem extension_step_one : prime_ideal_extension_step 1 z R e = exists_nonzero_coeff_expansion z R e := by
  simp [prime_ideal_extension_step, symmetric_power_matrix_one]

theorem prime_measure_finite_set_bound (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    prime_ideal_extension_step g' z R e ≤ prime_ideal_extension_step g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold prime_ideal_extension_step
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), symmetric_power_matrix_mul,
    ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ (map_le_of_entrywise_le fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (symmetric_power_matrix_lower_triangular hτ hlt))) _))

theorem extension_step_eq_of_proportional_rows (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    prime_ideal_extension_step g' z R e = prime_ideal_extension_step g z R e :=
  le_antisymm (prime_measure_finite_set_bound hg h) (prime_measure_finite_set_bound hg' (by linear_combination -h))

theorem symmetric_power_pullback_identity (hγ : γ.det ≠ 0) : (prime_ideal_extension_step (g * γ) z R e).exi_108 (symmetric_power_matrix γ e) = prime_ideal_extension_step g z R e := by
  have hu : IsUnit (symmetric_power_matrix γ e).det := isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hγ e)
  unfold prime_ideal_extension_step
  rw [symmetric_power_matrix_mul, ← int_102.Sub.ring_map_comp_compatible,
    int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    int_102.Sub.matrix_pullback_comp, Matrix.nonsing_inv_mul _ hu, int_102.Sub.comap_valuation_eq_one_iff_3]

theorem extension_step_eq_truncation_pullback (hz : is_bounded_integral_filtration z R) (he : 2 * R ≤ e) :
    exists_nonzero_coeff_expansion z R e = (exists_common_integral_basis z R).exi_108 (trunc K (2 * R) e) := by
  ext x
  rw [trunc_eq_select_cast he, int_102.Sub.mem_selection_preimage_iff, exists_common_integral_basis, mem_coordinate_product_iff, exists_nonzero_coeff_expansion, mem_coordinate_product_iff]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem extension_step_eq_evaluation_pullback {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : is_bounded_integral_filtration z R) (he : 2 * R ≤ e) :
    prime_ideal_extension_step g z R e = (exists_common_integral_basis z R).exi_108 (exists_eval_sub_eq_sum a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have dif_105 : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [exists_eval_sub_eq_sum, ← symmetric_power_pullback_identity (g := g) hγ, extension_step_eq_of_proportional_rows (g := 1) (by simp) dif_105 (by rw [h0]; simp),
    extension_step_one, extension_step_eq_truncation_pullback hz he, int_102.Sub.matrix_pullback_comp]

variable {k : ℕ} {D D' : Data_1 M k}

theorem degree_filtration_eq_matrix_image (D : Data_1 M k) (e : ℕ) : D.map_111 e = ⨅ v, prime_ideal_extension_step (D.g v) (D.z v) (D.R v) e := rfl

theorem degree_filtration_congr (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.map_111 e = D.map_111 e := by
  rw [degree_filtration_eq_matrix_image, degree_filtration_eq_matrix_image, hz, hR]
  exact iInf_congr fun v => extension_step_eq_of_proportional_rows (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem fiber_unchanged_under_extension (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.uniform_polynomial_criterion p) : D'.uniform_polynomial_criterion p ∧ D'.exi_113 p = D.exi_113 p := by
  have hoff : D'.uniform_polynomial_criterion p :=
    ⟨hp.1, fun v => by simpa only [Data_1.polynomial_expression_bound_map_of_monomials, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.exists_common_coordinate_indexing = D.exists_common_coordinate_indexing := funext fun a => by simp only [Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  refine ⟨hoff, Mri_100.ext (funext fun a => ?_)⟩
  rw [D'.step_eq_map_binary_monomial hoff, D.step_eq_map_binary_monomial hp, hidx, degree_filtration_congr hg hz hR]

theorem degree_filtration_successor (D : Data_1 M (k + 1)) (D₀ : Data_1 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.map_111 e = D₀.map_111 e ⊓ prime_ideal_extension_step (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, prime_ideal_extension_step (D₀.g v) (D₀.z v) (D₀.R v) e =
      prime_ideal_extension_step (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact extension_step_eq_of_proportional_rows (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [degree_filtration_eq_matrix_image, degree_filtration_eq_matrix_image]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem local_radius_pairing_bound (D : Data_1 M k) (he : 2 * D.arithmetic_compatibility_of_three_comparisons ≤ e) :
    Fin_101.eta_100 (D.map_111 e) = (e - 2 * D.arithmetic_compatibility_of_three_comparisons) * M.paired_integrals_eq_diagonal + ∑ v, ((D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.R v * M.paired_integrals_eq_diagonal) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.weighted_sum_bound_2 d]
  push_cast
  ring

theorem integral_basis_rank_formula (hz : is_bounded_integral_filtration z R) : Fin_101.eta_100 (exists_common_integral_basis z R) = z.mul_volume_ball_le_lintegral_of_circle_average + R * M.paired_integrals_eq_diagonal := by
  rw [hz.projection_coloring_eq, exists_common_integral_basis, rank_direct_sum_eq_sum, Finset.sum_range]

end IntegralMatrices
end Ari_102
