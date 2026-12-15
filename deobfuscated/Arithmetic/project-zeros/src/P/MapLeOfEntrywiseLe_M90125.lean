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
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h eva_108
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem hasse_deriv_succ_linear_mul (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      hasse_deriv_succ_x_mul]
  simp only [smul_eq_C_mul]; ring

theorem linear_pow_dvd_mul_hasse_deriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      hasse_deriv_succ_linear_mul]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def polynomial_linear_operator (D : Data_1 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem scaled_hasse_deriv_eq (D : Data_1 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    polynomial_linear_operator D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degree_transform_lt (D : Data_1 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (polynomial_linear_operator D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [scaled_hasse_deriv_eq]
  set P := ∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0
  refine degree_lt_of_nat_degree_lt fun eva_108 => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul eva_108
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => matrix_row_nat_degree_le_one _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have h_loc_102 : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : Data_1 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem truncated_matrix_le_degree_filtration (j e : ℕ) :
    (D.map_111 e).map (truncated_polynomial_matrix (polynomial_linear_operator D v₀ j) e (e + j * (k - 2))) ≤ D.map_111 (e + j * (k - 2)) := by
  rw [filtration_eq_inf_local, filtration_eq_inf_local]
  refine le_iInf fun v => (int_102.Sub.map_monomial_1 _ (iInf_le _ v)).trans ?_
  refine polynomial_matrix_degree_bound_3 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := degree_transform_lt D hk v₀ j (basis_polynomial_degree_lt (D.g v) hi)
  by_cases wed_100 : v = v₀
  · subst wed_100
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : matrix_row_polynomial (D.g v) 0 = C (D.g v 0 1) := by simp [matrix_row_polynomial, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * polynomial_linear_operator D v j (is_transcendence_basis_sum_elim (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (is_transcendence_basis_sum_elim (D.g v) e i).degree < (e - i : ℕ) :=
        degree_mul_lt (by rw [hl, ← C_pow, natDegree_C]) (row_polynomial_pow_degree_lt (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using degree_transform_lt D hk v j hb
    · show _ = matrix_row_polynomial (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.exists_uniform_weight_relation wed_100 (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : matrix_row_polynomial (D.g v) 0 ^ i ∣ matrix_row_polynomial (D.g v) 0 ^ j * hasseDeriv j (is_transcendence_basis_sum_elim (D.g v) e i) :=
      linear_pow_dvd_mul_hasse_deriv _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, matrix_row_polynomial (D.g u) 0
    have hP : polynomial_linear_operator D v₀ j (is_transcendence_basis_sum_elim (D.g v) e i) = matrix_row_polynomial (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [scaled_hasse_deriv_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨wed_100, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, degree_lt_of_nat_degree_lt fun eva_108 => ?_, hP⟩
    rw [hP] at hT
    have hl : matrix_row_polynomial (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [matrix_row_polynomial] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl eva_108)).2 hT
    rw [natDegree_mul hl eva_108, natDegree_pow, matrix_row_polynomial, natDegree_linear hα] at this
    simp only [id]; omega

theorem degree_filtration_le_step_sum (hoff : D.uniform_polynomial_criterion (0, 1)) (e : ℕ) :
    D.map_111 e ≤ deriv_eq_sum_of_weighted_sum fun j : Fin e => (D.map_111 (e + j * (k - 2))).map (binary_monomial_row (0, 1) _) := by
  intro x hx
  refine (mem_coordinate_product_iff _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, matrix_row_polynomial (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [matrix_row_polynomial, Data_1.polynomial_expression_bound_map_of_monomials] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := arithmeticAction_1 M.W (truncated_polynomial_matrix (polynomial_linear_operator D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, binary_map_apply_eq_sum, truncated_polynomial_matrix, scaled_hasse_deriv_eq, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (truncated_matrix_le_degree_filtration D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [binary_monomial_row, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [binary_monomial_row, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem map_le_of_entrywise_le {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (deriv_eq_sum_of_weighted_sum fun j : Fin e => A j).map T ≤ deriv_eq_sum_of_weighted_sum fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun r => ?_
  have : (fun _ : Unit => arithmeticAction_1 M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [binary_map_apply_eq_sum, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((mem_coordinate_product_iff _ _).1 hx j))

theorem add_degree_filtration_le_weighted_sum (D : Data_1 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.map_111 e ≤ deriv_eq_sum_of_weighted_sum fun j : Fin e => A j) :
    D.map_product_le_add_degree e e' ≤ exists_unimodular_of_eval_independent g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : matrix_row_polynomial g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [matrix_row_polynomial, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (deriv_eq_sum_of_weighted_sum fun r : Fin e' => A r) ≤ exists_unimodular_of_eval_independent g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', exi_110 e' (matrix_row_polynomial g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, exi_110, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => row_polynomial_reduction_mem hg A
        (fun s hs => hA hs ((mem_coordinate_product_iff _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [Data_1.map_product_le_add_degree]
  refine iSup_le fun i => ((int_102.Sub.map_monomial_1 _ h).trans (map_le_of_entrywise_le fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [rectangular_polynomial_matrix, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem rectangular_image_le_weighted_sum {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (exists_unimodular_of_eval_independent g A e).map (induced_rectangular_matrix g q e) ≤ deriv_eq_sum_of_weighted_sum fun j : Fin q => A j := by
  rw [exists_unimodular_of_eval_independent, int_102.Sub.ring_map_comp_compatible, induced_rectangular_matrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (det_symmetric_power_ne_zero hg e).isUnit,
    Matrix.mul_one]
  exact map_le_of_entrywise_le fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem coordinate_index_sub_nat (D : Data_1 M k) {β : ℝ} (h : D.exists_common_coordinate_indexing β ≠ 0) (n : ℕ) : D.exists_common_coordinate_indexing (β - n) = D.exists_common_coordinate_indexing β + n := by
  simp only [Data_1.exists_common_coordinate_indexing, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem step_residue_bound_le_weighted_sum (D : Data_1 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.uniform_polynomial_criterion (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.exi_107.step β).exists_glued_residue_data g q ≤
      deriv_eq_sum_of_weighted_sum fun j : Fin q => (D.exi_107.exi_113 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.uniform_polynomial_criterion (matrix_coordinate_pair g) :=
    ⟨by simp [matrix_coordinate_pair, h₁, hc], fun v => by simpa [Data_1.polynomial_expression_bound_map_of_monomials, matrix_coordinate_pair, h₁, hc] using hoff.2 v⟩
  have valuation_condition_of_analytic_hypotheses : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.exi_107.exi_113 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.exi_107.exi_113 (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) valuation_condition_of_analytic_hypotheses) β)
  have hE : D.map_111 (D.exists_common_coordinate_indexing β) ≤
      deriv_eq_sum_of_weighted_sum fun j : Fin (D.exists_common_coordinate_indexing β) => (D.exi_107.exi_113 (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (degree_filtration_le_step_sum D hk h₀ hoff _).trans (submodule_family_sum_mono fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
    change _ = (D.model_at_level (D.exists_common_coordinate_indexing _)).exi_113 (0, 1)
    rw [D.fiber_eq_map_binary_monomial _ hoff, coordinate_index_sub_nat D (by have := j.2; omega)]
  rw [show D.exi_107.step β = D.model_at_level (D.exists_common_coordinate_indexing β) from rfl, ← D.model_map_induced_matrix hg hz _ q q le_rfl]
  exact (int_102.Sub.map_monomial_1 _
      (add_degree_filtration_le_weighted_sum D hg h₁ hA (by omega) hE)).trans (rectangular_image_le_weighted_sum hg _ (by omega))

theorem matrix_coordinate_exceptional_fiber (D : Data_1 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.uniform_polynomial_criterion (matrix_coordinate_pair g)) (β : ℝ) (q : ℕ) : (D.exi_107.step β).exists_glued_residue_data g q ≤
      deriv_eq_sum_of_weighted_sum fun j : Fin q => (D.exi_107.exi_113 (matrix_coordinate_pair g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, symplectic_entry_eq_dot_product, h_loc_17818, frame_sub_ne_zero, h_loc_8636⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have dif_105 : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, symplectic_entry_eq_dot_product, h_loc_17818, frame_sub_ne_zero, h_loc_8636] at h
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, matrix_coordinate_pair]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ dif_105.isUnit, Matrix.nonsing_inv_mul _ dif_105.isUnit⟩
  let D' : Data_1 M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, dif_105]
    exists_uniform_weight_relation := fun v w hvw h => D.exists_uniform_weight_relation hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right dif_105
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have hlo_133 : D'.exi_107.exi_113 (0, 1) = D.exi_107.exi_113 (matrix_coordinate_pair g) := by
    rw [matrix_action_on_pair D D' γ dif_105 (fun _ => rfl) rfl (0, 1)]
    simp [matrix_coordinate_pair, h_loc_17818, h_loc_8636]
  rw [← SaturatedSiegelFamilyData.glued_residue_data_mobius_invariant _ γ' g q, ← aggregate_step_transform D D' γ' (fun _ => rfl) rfl β, ← hlo_133]
  refine step_residue_bound_le_weighted_sum D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, symplectic_entry_eq_dot_product, frame_sub_ne_zero]; ring
  · convert hoff.2 v using 1
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, D', matrix_coordinate_pair, Matrix.mul_apply, Fin.sum_univ_two, h_loc_17818, h_loc_8636]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg dif_105
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_loc_17818, h_loc_8636]; ring

end NumberFieldGenerationBounds
end weighted_atlas_transform
end Ari_102
