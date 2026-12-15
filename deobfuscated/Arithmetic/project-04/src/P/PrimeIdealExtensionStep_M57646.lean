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

theorem pow_dvd_symmetric_power_entry (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ symmetric_power_matrix g e i j := by
  rw [symmetric_power_matrix, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [matrix_row_polynomial, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem symmetric_power_matrix_lower_triangular (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : symmetric_power_matrix g e i j = 0 := by
  have := pow_dvd_symmetric_power_entry (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem triangular_action_entry (a c : A) (j i : Fin e) :
    symmetric_power_matrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : matrix_row_polynomial !![1, a; 0, c] 0 = X + C a := by simp [matrix_row_polynomial]
  have l' : matrix_row_polynomial !![1, a; 0, c] 1 = C c := by simp [matrix_row_polynomial]
  rw [symmetric_power_matrix, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def exists_eval_sub_eq_sum (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * symmetric_power_matrix !![1, a; 0, c] e

theorem trunc_mul_apply {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem binomial_matrix_entry {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    exists_eval_sub_eq_sum a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [exists_eval_sub_eq_sum, trunc_mul_apply h, triangular_action_entry]
  rfl

theorem cast_integer_evaluation_matrix {q : ℕ} (h : q ≤ e) (a c : ℕ) : cast_int_matrix ℚ (exists_eval_sub_eq_sum (a : ℤ) c q e) = exists_eval_sub_eq_sum (a : ℚ) c q e := by
  ext j i
  simp [binomial_matrix_entry h]

theorem power_dvd_symmetric_matrix_entry {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (exists_eval_sub_eq_sum a c q e * symmetric_power_matrix g e) j i := by
  rw [exists_eval_sub_eq_sum, Matrix.mul_assoc, ← symmetric_power_matrix_mul, trunc_mul_apply h]
  simpa [Matrix.mul_apply] using pow_dvd_symmetric_power_entry (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_le_of_entrywise_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (deriv_eq_sum_of_weighted_sum U).map t ≤ deriv_eq_sum_of_weighted_sum V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [binary_map_apply_eq_sum]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((mem_coordinate_product_iff _ _).1 hx i))

def exists_nonzero_coeff_expansion (z : M.F) (R e : ℕ) : M.Sub (Fin e) := deriv_eq_sum_of_weighted_sum fun j : Fin e => z.step (R - j)
def prime_ideal_extension_step (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (exists_nonzero_coeff_expansion z R e).map (symmetric_power_matrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem extension_step_one : prime_ideal_extension_step 1 z R e = exists_nonzero_coeff_expansion z R e := by rw [prime_ideal_extension_step, symmetric_power_matrix_one, int_102.Sub.map_one_1]

theorem prime_measure_finite_set_bound (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : prime_ideal_extension_step g' z R e ≤ prime_ideal_extension_step g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [prime_ideal_extension_step, e₁, symmetric_power_matrix_mul, ← int_102.Sub.ring_map_comp_compatible]
  refine map_monomial_1 _ (map_le_of_entrywise_le fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (symmetric_power_matrix_lower_triangular e₂ hlt)

theorem extension_step_eq_of_proportional_rows (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    prime_ideal_extension_step g' z R e = prime_ideal_extension_step g z R e :=
  le_antisymm (prime_measure_finite_set_bound hg h) (prime_measure_finite_set_bound hg' (by linear_combination -h))

theorem symmetric_power_pullback_identity (hγ : γ.det ≠ 0) : (prime_ideal_extension_step (g * γ) z R e).exi_108 (symmetric_power_matrix γ e) = prime_ideal_extension_step g z R e := by
  rw [prime_ideal_extension_step, symmetric_power_matrix_mul, ← int_102.Sub.ring_map_comp_compatible, inf_comap_map_eq_sup,
    map_bot_of_left_inverse (Matrix.nonsing_inv_mul _ (det_symmetric_power_ne_zero hγ e).isUnit), sup_bot_eq, prime_ideal_extension_step]

theorem extension_step_eq_truncation_pullback (hz : is_bounded_integral_filtration z R) (he : 2 * R ≤ e) : exists_nonzero_coeff_expansion z R e = (exists_common_integral_basis z R).exi_108 (trunc K (2 * R) e) := by
  have trunc_apply_1 : ∀ x : Fin e → M.W, arithmeticAction_1 M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    matrix_action_eq_reindex _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine ext_apply_of_mem fun x => ?_
  rw [mem_matrix_preimage_iff, trunc_apply_1, exists_nonzero_coeff_expansion, exists_common_integral_basis, mem_coordinate_product_iff, mem_coordinate_product_iff]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact subfield_condition_top _

theorem extension_step_eq_evaluation_pullback {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : is_bounded_integral_filtration z R)
    (he : 2 * R ≤ e) : prime_ideal_extension_step g z R e = (exists_common_integral_basis z R).exi_108 (exists_eval_sub_eq_sum a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← symmetric_power_pullback_identity hγ, exists_eval_sub_eq_sum, ← matrix_pullback_comp, ← extension_step_eq_truncation_pullback hz he, ← extension_step_one,
    extension_step_eq_of_proportional_rows (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : Data_1 M k}

theorem degree_filtration_eq_matrix_image (D : Data_1 M k) (e : ℕ) : D.map_111 e = ⨅ v, prime_ideal_extension_step (D.g v) (D.z v) (D.R v) e := rfl

theorem degree_filtration_congr (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.map_111 e = D.map_111 e := by
  rw [degree_filtration_eq_matrix_image, degree_filtration_eq_matrix_image, hz, hR]
  exact iInf_congr fun v => extension_step_eq_of_proportional_rows (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem fiber_unchanged_under_extension (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.uniform_polynomial_criterion p) :
    D'.uniform_polynomial_criterion p ∧ D'.exi_113 p = D.exi_113 p := by
  have hp' : D'.uniform_polynomial_criterion p := ⟨hp.1, fun v => by rw [Data_1.polynomial_expression_bound_map_of_monomials, hg]; exact hp.2 v⟩
  refine ⟨hp', Mri_100.ext (funext fun a => ?_)⟩
  have idx : D'.exists_common_coordinate_indexing a = D.exists_common_coordinate_indexing a := by rw [Data_1.exists_common_coordinate_indexing, Data_1.arithmetic_compatibility_of_three_comparisons, hR]; rfl
  rw [D'.step_eq_map_binary_monomial hp', D.step_eq_map_binary_monomial hp, degree_filtration_congr hg hz hR, idx]

theorem degree_filtration_successor (D : Data_1 M (k + 1)) (D₀ : Data_1 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.map_111 e = D₀.map_111 e ⊓ prime_ideal_extension_step (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have sta_101 : ∀ v, prime_ideal_extension_step (D₀.g v) (D₀.z v) (D₀.R v) e = prime_ideal_extension_step (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact extension_step_eq_of_proportional_rows (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [degree_filtration_eq_matrix_image, degree_filtration_eq_matrix_image]
  simp only [sta_101]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem local_radius_pairing_bound (D : Data_1 M k) (he : 2 * D.arithmetic_compatibility_of_three_comparisons ≤ e) :
    Fin_101.eta_100 (D.map_111 e) = (e - 2 * D.arithmetic_compatibility_of_three_comparisons) * M.paired_integrals_eq_diagonal + ∑ v, ((D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.R v * M.paired_integrals_eq_diagonal) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.weighted_sum_bound_2]
  push_cast
  ring

theorem integral_basis_rank_formula (hz : is_bounded_integral_filtration z R) : Fin_101.eta_100 (exists_common_integral_basis z R) = z.mul_volume_ball_le_lintegral_of_circle_average + R * M.paired_integrals_eq_diagonal := by
  rw [exists_common_integral_basis, rank_direct_sum_eq_sum, hz.projection_coloring_eq, ← Fin.sum_univ_eq_sum_range fun i => Fin_101.eta_100 (z.step (R - i))]

end IntegralMatrices
end Ari_102
