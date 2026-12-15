module

public import P.DataReindexShift_M26028
public import P.IsTranscendenceBasisSumElim_M56262
import P.GaloisWeightSupportBound_M46227

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace NumberFieldGenerationBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

theorem hasse_deriv_succ_x_mul (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasse_deriv_succ_linear_mul (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasse_deriv_succ_x_mul,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem linear_pow_dvd_mul_hasse_deriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasse_deriv_succ_linear_mul, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def polynomial_linear_operator (D : Data_1 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem scaled_hasse_deriv_eq (D : Data_1 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    polynomial_linear_operator D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degree_transform_lt (D : Data_1 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (polynomial_linear_operator D v₀ j f).degree < (e + j * (k - 2) : ℕ) := degree_lt_of_nat_degree_lt fun eva_108 => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul eva_108
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => matrix_row_nat_degree_le_one _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : Data_1 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem truncated_matrix_le_degree_filtration (j e : ℕ) :
    (D.map_111 e).map (truncated_polynomial_matrix (polynomial_linear_operator D v₀ j) e (e + j * (k - 2))) ≤ D.map_111 (e + j * (k - 2)) := by
  rw [filtration_eq_inf_local, filtration_eq_inf_local]
  refine le_iInf fun v => (int_102.Sub.map_monomial_1 _ (iInf_le _ v)).trans (polynomial_matrix_degree_bound_3 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | wed_100
  · refine ⟨polynomial_linear_operator D v j (matrix_row_polynomial (D.g v) 1 ^ (e - 1 - i)),
      (degree_transform_lt D hk v j (row_polynomial_pow_degree_lt _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [is_transcendence_basis_sum_elim, matrix_row_polynomial, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.exists_uniform_weight_relation wed_100 (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : matrix_row_polynomial (D.g v) 0 ^ i ∣ polynomial_linear_operator D v₀ j (is_transcendence_basis_sum_elim (D.g v) e i) :=
      (linear_pow_dvd_mul_hasse_deriv _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨wed_100, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, degree_lt_of_nat_degree_lt fun eva_108 => ?_, hf⟩
    have deg : (matrix_row_polynomial (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : matrix_row_polynomial (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl eva_108)).2 (degree_transform_lt D hk v₀ j (basis_polynomial_degree_lt (D.g v) hi))
    rw [hf, natDegree_mul hl eva_108, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem degree_filtration_le_step_sum (hoff : D.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    D.map_111 e ≤ deriv_eq_sum_of_weighted_sum fun j : Fin e => (D.map_111 (e + j * (k - 2))).map (binary_monomial_row (0, 1) _) := by
  intro x hx
  refine (mem_coordinate_product_iff _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data_1.polynomial_expression_bound_map_of_monomials] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, truncated_matrix_le_degree_filtration D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), binary_map_apply_eq_sum,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [truncated_polynomial_matrix, scaled_hasse_deriv_eq, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [binary_monomial_row, eval_prod, matrix_row_polynomial]
  · simp [truncated_polynomial_matrix, scaled_hasse_deriv_eq, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [binary_monomial_row, this]
end Normal

theorem add_degree_filtration_le_weighted_sum (D : Data_1 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.map_111 e ≤ deriv_eq_sum_of_weighted_sum fun j : Fin e => A j) :
    D.map_product_le_add_degree e e' ≤ exists_unimodular_of_eval_independent g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (int_102.Sub.map_monomial_1 _ (h.trans_eq (initial_segment_eq_fin_sum A e).symm)).trans ?_
  refine polynomial_matrix_degree_bound_3 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (degree_x_pow_lt ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, is_transcendence_basis_sum_elim, matrix_row_polynomial, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem rectangular_image_le_weighted_sum {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (exists_unimodular_of_eval_independent g A e).map (induced_rectangular_matrix g q e) ≤ deriv_eq_sum_of_weighted_sum fun j : Fin q => A j := by
  have : induced_rectangular_matrix g q e * symmetric_power_matrix g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (det_symmetric_power_ne_zero hg e).isUnit
  rw [exists_unimodular_of_eval_independent, int_102.Sub.ring_map_comp_compatible, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun j => ?_
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (mem_coordinate_product_iff _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem coordinate_index_sub_nat (D : Data_1 M k) {β : ℝ} (h : D.exists_common_coordinate_indexing β ≠ 0) (n : ℕ) : D.exists_common_coordinate_indexing (β - n) = D.exists_common_coordinate_indexing β + n := by
  simp only [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem step_residue_bound_le_weighted_sum (D : Data_1 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.uniform_polynomial_criterion (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.exi_107.step β).exists_glued_residue_data g q ≤
      deriv_eq_sum_of_weighted_sum fun j : Fin q => (D.exi_107.exi_113 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have h_loc_8203 : D.uniform_polynomial_criterion (matrix_coordinate_pair g) :=
    ⟨by simp [matrix_coordinate_pair, hc], fun v => by simpa [Data_1.polynomial_expression_bound_map_of_monomials, matrix_coordinate_pair, h₁, hc] using hoff.2 v⟩
  refine (D.model_map_induced_matrix hg h_loc_8203 (D.exists_common_coordinate_indexing β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.exists_common_coordinate_indexing β) 0 with h | h
  · rw [h, int_102.Sub.map_le_iff_le_comap_2]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.map_111 (D.exists_common_coordinate_indexing β + j * (k - 2))).map (binary_monomial_row (0, 1) _) := fun i j h =>
    D.monotone_binary_monomial_image hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (int_102.Sub.map_monomial_1 _ (add_degree_filtration_le_weighted_sum D hg h₁ mono (Nat.le_add_right _ q) (degree_filtration_le_step_sum D hk h₀ hoff _))).trans
    ((rectangular_image_le_weighted_sum hg _ (Nat.le_add_left q _)).trans (submodule_family_sum_mono fun j => ?_))
  rw [Data_1.binary_monomial_pushforward, D.fiber_eq_map_binary_monomial _ hoff, ← coordinate_index_sub_nat D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem matrix_coordinate_exceptional_fiber (D : Data_1 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) (β : ℝ) (q : ℕ) : (D.exi_107.step β).exists_glued_residue_data g q ≤
      deriv_eq_sum_of_weighted_sum fun j : Fin q => (D.exi_107.exi_113 (matrix_coordinate_pair g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, matrix_coordinate_pair]
    linear_combination h)
  have exists_uniform_weight_relation : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.exists_uniform_weight_relation h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : Data_1 M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, exists_uniform_weight_relation,
    D.z, D.R, D.int⟩
  have fib : E.exi_107.exi_113 (0, 1) = D.exi_107.exi_113 (matrix_coordinate_pair g) := by
    rw [matrix_action_on_pair D E γ hγ (fun _ => rfl) rfl]
    simp [γ, matrix_coordinate_pair]
  have exists_glued_residue_data : (E.exi_107.step β).exists_glued_residue_data (g * γ) q = (D.exi_107.step β).exists_glued_residue_data g q := by
    rw [aggregate_step_transform D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact SaturatedSiegelFamilyData.glued_residue_data_mobius_invariant _ _ g q
  rw [← fib, ← exists_glued_residue_data]
  refine step_residue_bound_le_weighted_sum E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data_1.polynomial_expression_bound_map_of_monomials, matrix_coordinate_pair] using hoff.2 v
  · simp [row, γ, mul_comm]

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
