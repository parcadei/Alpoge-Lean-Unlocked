module
public import P.InfTruncationMem_M68296
public import P.MapLocalMeanSquareLe_M50172
public import P.RelEqMapAddKernel_M29907
public import P.WeightedRootPolynomialSpec_M52163
import P.RelTriangle_M51352

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem matrix_diagonal_one (J : ℕ) : integral_coefficient_matrix J J = 1 := by
  ext r i
  simp [integral_coefficient_matrix, Matrix.one_apply, Fin.ext_iff]

theorem transition_matrix_succ {J N : ℕ} (h : J ≤ N) : integral_coefficient_matrix J (N + 1) = integral_coefficient_matrix N (N + 1) * integral_coefficient_matrix J N := by
  ext r i
  simp only [integral_coefficient_matrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem transition_matrix_step_eq_sub (N : ℕ) : integral_coefficient_matrix N (N + 1) = linear_form_mul_matrix (1 : ℤ) 1 N - linear_form_mul_matrix (1 : ℤ) 0 N := by
  ext r i
  simp [integral_coefficient_matrix, linear_form_mul_matrix]

theorem cast_int_matrix_mul {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    cast_int_matrix 𝔽 (s * t) = cast_int_matrix 𝔽 s * cast_int_matrix 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem map_step_le_succ (G : GradedWittAction M) (N : ℕ) :
    (G.S N).map (cast_int_matrix 𝔽 (integral_coefficient_matrix N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.eventually_ker_le_eval_ker N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.eventually_ker_le_eval_ker N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : cast_int_matrix 𝔽 (integral_coefficient_matrix N (N + 1)) = cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) 1 N) - cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) 0 N) := by
    rw [transition_matrix_step_eq_sub]
    ext r i
    simp [cast_int_matrix]
  rw [hc]
  rw [int_102.Sub.le_iff_pointwise] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [matrix_action_sub]
  exact (G.S (N + 1)).1.sub_mem (h1 (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩)) (h0 (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩))

theorem map_transition_le (G : GradedWittAction M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (cast_int_matrix 𝔽 (integral_coefficient_matrix J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : cast_int_matrix 𝔽 (integral_coefficient_matrix J J) = 1 := by
      rw [matrix_diagonal_one]
      ext r i
      simp [cast_int_matrix, Matrix.one_apply]
    rw [h1, int_102.Sub.map_one_1]
  | succ N h_le_3282 ih =>
    rw [transition_matrix_succ h_le_3282, cast_int_matrix_mul, ← int_102.Sub.ring_map_comp_compatible]
    exact (int_102.Sub.map_monomial_1 _ ih).trans (map_step_le_succ G N)

theorem local_mean_square_mono_1 {S S' : M.Sub ι} (h : S ≤ S') : mat_100 b n E S ≤ mat_100 b n E S' :=
  inf_le_inf_left _ ((Closed_1.transform_le_transform_iff (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.disjoint_average_norm_dist_bounds.monotone h))

theorem graded_degree_defect_bound (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (G : GradedWittAction M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((mat_100 b n E (G.S (k + J))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J)))
        (T.exists_uniform_valuation_bound_of_is_algebraic s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := weighted_root_matrix_right_inverse v P J k
  have hle : mat_100 b n E (G.S J) ≤ (mat_100 b n E (G.S (k + J))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J)) := by
    calc mat_100 b n E (G.S J)
        = ((mat_100 b n E (G.S J)).map (integral_coefficient_matrix J (k + J))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J)) := by
          rw [int_102.Sub.ring_map_comp_compatible, hRI, int_102.Sub.map_one_1]
      _ ≤ (mat_100 b n E ((G.S J).map (cast_int_matrix 𝔽 (integral_coefficient_matrix J (k + J))))).map
            (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J)) :=
          int_102.Sub.map_monomial_1 _ (map_local_mean_square_le b hE hn _ _)
      _ ≤ (mat_100 b n E (G.S (k + J))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J)) :=
          int_102.Sub.map_monomial_1 _ (local_mean_square_mono_1 b (map_transition_le G J (k + J) (by omega)))
  have hei_109 : ENNReal.ofReal (s * Fin_101.eta_100 (G.S J)) ≤
      T.rel ((mat_100 b n E (G.S (k + J))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J))) (T.exists_uniform_valuation_bound_of_is_algebraic s (n.pow (Fin J))) := by
    rw [← scaled_rank_measure b hE hn hon h_loc_10796 (G.S J) hs]
    exact Ari_102.MatrixSubspaces_1.rel_monotone_left _ hle _
  have height_linear_forms_le : T.rel ((mat_100 b n E (G.S (k + J))).map (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J)))
      (T.exists_uniform_valuation_bound_of_is_algebraic s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (mat_100 b n E ((G.S (k + J)).map
      (cast_int_matrix 𝔽 (int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J))))) (T.exists_uniform_valuation_bound_of_is_algebraic s (n.pow (Fin J)))) ?_ ?_
    · rw [scaled_rank_measure b hE hn hon h_loc_10796 _ hs]
      exact ENNReal.ofReal_ne_top
    · exact Ari_102.MatrixSubspaces_1.rel_monotone_left _ (map_local_mean_square_le b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * Fin_101.eta_100 (G.S J) := mul_le_mul_of_nonneg_left (G.value_le_lift J) hs
    _ ≤ (ENNReal.ofReal (s * Fin_101.eta_100 (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono height_linear_forms_le hei_109

end com_125.Field.NumberFieldPrimeSets
