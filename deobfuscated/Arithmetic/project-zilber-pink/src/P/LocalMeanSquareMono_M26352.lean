module
public import P.InfTruncationMem_M68296
public import P.MapLocalMeanSquareLe_M50172
public import P.RelEqMapAddKernel_M29907
public import P.WeightedRootPolynomialSpec_M52163
import P.RelNeTopOfGenericFiberwise_M93406
import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace WeightedLatticeFiltration

theorem average_distance_le_local_mean_square {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.disjoint_average_norm_dist_bounds S ≤ mat_100 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (int_102.Sub.span_insert_one_pow_mono hon)) ?_
  have h := Closed_1.span_power_bound_antitone_1 (show -E ≤ 0 by linarith) hB.1
  rwa [Closed_1.zero_stage_eq_self hB.1] at h

theorem origin_le_negative_shift {T : Closed_1} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o := by
  have h_loc_4813 : T.o ∈ T.C Unit := T.matrix_card_le Unit Ari_102.FiniteMatrixIntegration.origin_mem_lattice
  have h := Closed_1.span_power_bound_antitone_1 (show -E ≤ 0 by linarith) h_loc_4813
  rwa [Closed_1.zero_stage_eq_self h_loc_4813] at h

theorem shift_le_origin {T : Closed_1} {n : T.Sub Unit} {E : ℝ} (twice_const_le : n ∈ T.C Unit) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) :
    T.exists_uniform_valuation_bound_of_is_algebraic E n ≤ T.o := by
  have h_loc_4813 : T.o ∈ T.C Unit := T.matrix_card_le Unit Ari_102.FiniteMatrixIntegration.origin_mem_lattice
  have h := (Closed_1.transform_le_transform_iff E twice_const_le (T.iterate_mem_ratio_closure _ _ h_loc_4813)).2 h_loc_10796
  rwa [← Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813, add_neg_cancel, Closed_1.zero_stage_eq_self h_loc_4813] at h

theorem local_mean_square_mono {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : mat_100 b n E S ≤ mat_100 b n E S' :=
  inf_le_inf_left _ ((Closed_1.transform_le_transform_iff (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.disjoint_average_norm_dist_bounds.monotone h))

theorem local_mean_square_monotone {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    mat_100 b T.o E S ≤ mat_100 b n E S :=
  inf_le_inf_right _ (int_102.Sub.span_insert_one_pow_mono hon)

theorem submodule_scale_comparison {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (S : M.Sub ι) : T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E S) ≤ mat_100 b T.o E S := by
  have twice_const_le : n ∈ T.C Unit := T.matrix_card_le Unit hn
  rw [← local_mean_square_scale b hE hn hon h_loc_10796 S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [Closed_1.transform_pow _ twice_const_le]
  exact int_102.Sub.span_insert_one_pow_mono (shift_le_origin twice_const_le h_loc_10796)

theorem subobject_realization_bound {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (mat_100 b n E S) (T.exists_uniform_valuation_bound_of_is_algebraic t (mat_100 b n E S)) = ENNReal.ofReal (t * Fin_101.eta_100 S) := by
  rw [← scaled_rank_measure b hE hn hon h_loc_10796 S ht]
  apply RelativeSubmoduleMeasure.rel_eq_of_inf_eq
  rw [local_mean_square_scale b hE hn hon h_loc_10796 S ht, inf_eq_right.2 (T.ackermann_iterate_bound t ht _ (inf_truncation_mem b hn S))]

theorem submodule_interval_bound {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (S : M.Sub ι) : T.rel (mat_100 b n E S) (mat_100 b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [subobject_realization_bound b hE hn hon h_loc_10796 S hE]; exact ENNReal.ofReal_ne_top)
    (RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ (submodule_scale_comparison b hE hn hon h_loc_10796 S))

theorem exists_linear_form_left_inverse (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * linear_form_mul_matrix (1 : ℤ) (-u) N = 1 := by
  refine ⟨monomial_div_by_monic_coeff_matrix (weighted_root_polynomial u 1 1) N (N + 1), ?_⟩
  have h := (weighted_root_matrix_right_inverse u 1 1 N).2.2.1
  have hq : rectangular_polynomial_matrix (weighted_root_polynomial u 1 1) N (N + 1) = linear_form_mul_matrix (1 : ℤ) (-u) N := by
    have hp : weighted_root_polynomial u 1 1 = Polynomial.X - Polynomial.C u := by simp [weighted_root_polynomial]
    ext r i
    rw [hp]
    simp only [rectangular_polynomial_matrix, linear_form_mul_matrix, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem graded_witt_action_bound_1 {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (G : GradedWittAction M) (N : ℕ) (u : ℤ) :
    mat_100 b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).exi_108 (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) =
      (mat_100 b n E (G.S N)).map (linear_form_mul_matrix (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := exists_linear_form_left_inverse u N
  rw [local_reduction_inf_kernel b hE hn, G.eventually_ker_le_eval_ker N u, local_reduction_map b hE hn hon h_loc_10796 _ s hs]

theorem graded_action_reduction_bound {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (G : GradedWittAction M) (N : ℕ) (u : ℤ) :
    T.rel (mat_100 b n E (G.S (N + 1))) (mat_100 b T.o E (G.S (N + 1))) =
      T.rel ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)))
          ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (mat_100 b n E (G.S N)) (mat_100 b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := exists_linear_form_left_inverse u N
  rw [rel_eq_map_add_kernel (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) (local_mean_square_monotone b E hon _),
    graded_witt_action_bound_1 b hE hn hon h_loc_10796 G N u,
    graded_witt_action_bound_1 b hE Ari_102.FiniteMatrixIntegration.origin_mem_lattice le_rfl (origin_le_negative_shift hE) G N u, mapped_relation_eq_base _ s hs]

theorem graded_monomial_reduction_bound {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (G : GradedWittAction M) (N : ℕ) (u : ℤ) :
    T.rel ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.S (N + 1)))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * Fin_101.eta_100 (G.S N)) = ENNReal.ofReal (E * Fin_101.eta_100 (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := exists_linear_form_left_inverse u N
  have hXC : mat_100 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := inf_truncation_mem b hn _
  have h_mem_1213 : mat_100 b n E (G.S N) ∈ T.C (Fin N) := inf_truncation_mem b hn _
  have h1 := rel_eq_map_add_kernel (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) (T.ackermann_iterate_bound E hE _ hXC)
  have hk : T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).exi_108 (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.S N))).map (linear_form_mul_matrix (1 : ℤ) (-u) N) := by
    rw [← Closed_1.map_end_pow_apply E _ h_mem_1213, ← graded_witt_action_bound_1 b hE hn hon h_loc_10796 G N u]
    have e := Closed_1.scale_inf_comap E (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [Closed_1.transform_bot_1] at e
    exact e.symm
  rw [hk, graded_witt_action_bound_1 b hE hn hon h_loc_10796 G N u, mapped_relation_eq_base _ s hs, subobject_realization_bound b hE hn hon h_loc_10796 _ hE,
    subobject_realization_bound b hE hn hon h_loc_10796 _ hE] at h1
  exact h1.symm

theorem graded_action_interval_bound {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (G : GradedWittAction M) (N : ℕ) (u : ℤ) :
    T.rel (mat_100 b n E (G.fib u))
        ((mat_100 b n E (G.S N)).map (binary_monomial_row ((u, 1) : ℤ × ℤ) N) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u))) +
      T.rel ((mat_100 b n E (G.S N)).map (binary_monomial_row ((u, 1) : ℤ × ℤ) N)) (T.exists_uniform_valuation_bound_of_is_algebraic E n) = ENNReal.ofReal (E * G.rk) := by
  have h_loc_19166 : (mat_100 b n E (G.S N)).map (binary_monomial_row ((u, 1) : ℤ × ℤ) N) ≤ mat_100 b n E (G.fib u) :=
    (map_local_mean_square_le b hE hn _ _).trans (local_mean_square_mono b n E (G.absolute_value_comparison_of_extension_tests N u))
  have hXC : mat_100 b n E (G.fib u) ∈ T.C Unit := inf_truncation_mem b hn _
  have hpX := T.ackermann_iterate_bound E hE _ hXC
  have e := T.rel_add (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u)) ≤
    (mat_100 b n E (G.S N)).map (binary_monomial_row ((u, 1) : ℤ × ℤ) N) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u))) (sup_le h_loc_19166 hpX)
  rw [subobject_realization_bound b hE hn hon h_loc_10796 _ hE, G.fiber_rank_eq, RelativeSubmoduleMeasure.rel_sup_right_1] at e
  rw [e]
  congr 1
  apply RelativeSubmoduleMeasure.rel_eq_of_inf_eq
  rw [← local_mean_square_scale b hE hn hon h_loc_10796 _ hE, Closed_1.pow_unit_1, ← inf_assoc, inf_eq_left.2 h_loc_19166]

end WeightedLatticeFiltration

open WeightedLatticeFiltration in
theorem lifting_weight_le_relative_weight (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (G : GradedWittAction M) (N : ℕ) (u : ℤ) :
    subobject_realization_error b n E (G.S (N + 1)) - subobject_realization_error b n E (G.S N) - local_component_lifting b T.o E G (N + 1) u E ≤
        T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib u)) n ∧
      T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib u)) n ≤
        subobject_realization_error b n E (G.S (N + 1)) - subobject_realization_error b n E (G.S N) + local_component_lifting b n E G (N + 1) u E := by
  classical
  have h_loc_14323 : T.o ∈ T.L Unit := Ari_102.FiniteMatrixIntegration.origin_mem_lattice
  have h_loc_13249 : T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o := origin_le_negative_shift hE
  have hrk : 0 ≤ G.rk := by rw [← G.fiber_rank_eq u]; unfold Fin_101.eta_100; exact ENNReal.toReal_nonneg
  have h_loc_23715 : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have h_loc_16210 : T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds (G.fib u)) n =
      (T.rel (mat_100 b n E (G.fib u)) (mat_100 b T.o E (G.fib u))).toReal := by
    have h0 := average_distance_relative_bound b hE h_loc_14323 le_rfl h_loc_13249 (G.fib u)
    rw [Closed_1.relative_weight_principal_basis (b.pure _).1] at h0
    have hz : T.rel (mat_100 b T.o E (G.fib u)) (b.disjoint_average_norm_dist_bounds (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : mat_100 b T.o E (G.fib u) = b.disjoint_average_norm_dist_bounds (G.fib u) := le_antisymm (T.strict hz) (average_distance_le_local_mean_square b hE le_rfl _)
    rw [(average_distance_relative_bound b hE hn hon h_loc_10796 (G.fib u)).2, hY]
  have hXC : mat_100 b n E (G.fib u) ∈ T.C Unit := inf_truncation_mem b hn _
  have h_le_2627 : mat_100 b T.o E (G.fib u) ∈ T.C Unit := inf_truncation_mem b h_loc_14323 _
  have h_mem_263 : mat_100 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := inf_truncation_mem b hn _
  have h_loc_24903 : (mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.matrix_mem_1 _ _ h_mem_263
  have h_le_7322 : T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u)) ≤ mat_100 b T.o E (G.fib u) := submodule_scale_comparison b hE hn hon h_loc_10796 _
  have hYX : mat_100 b T.o E (G.fib u) ≤ mat_100 b n E (G.fib u) := local_mean_square_monotone b E hon _
  have h_loc_10700 : (mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ≤ mat_100 b n E (G.fib u) :=
    (map_local_mean_square_le b hE hn _ _).trans (local_mean_square_mono b n E (G.absolute_value_comparison_of_extension_tests (N + 1) u))
  have h_loc_5074 : (mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ≤ mat_100 b T.o E (G.fib u) :=
    (map_local_mean_square_le b hE h_loc_14323 _ _).trans (local_mean_square_mono b T.o E (G.absolute_value_comparison_of_extension_tests (N + 1) u))
  have h_loc_20247 : (mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) :=
    int_102.Sub.map_monomial_1 _ (local_mean_square_monotone b E hon _)
  have h_loc_15995 : (T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.S (N + 1)))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) :=
    int_102.Sub.map_monomial_1 _ (submodule_scale_comparison b hE hn hon h_loc_10796 _)
  have h_loc_2949 : (T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.S (N + 1)))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u)) := by
    rw [← Closed_1.map_end_pow_apply E _ h_mem_263]
    exact (Closed_1.transform_le_transform_iff E h_loc_24903 hXC).2 h_loc_10700
  have h_le_6601 : T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b T.o E (G.fib u)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u)) :=
    (Closed_1.transform_le_transform_iff E h_le_2627 hXC).2 hYX
  have joint_observable_filtration := graded_action_reduction_bound b hE hn hon h_loc_10796 G N u
  have dimension_eq_1 := submodule_interval_bound b hE hn hon h_loc_10796 (G.S (N + 1))
  have h_loc_21666 := submodule_interval_bound b hE hn hon h_loc_10796 (G.S N)
  rw [joint_observable_filtration] at dimension_eq_1
  have hg := (ENNReal.add_ne_top.1 dimension_eq_1).1
  have h_loc_16674 : subobject_realization_error b n E (G.S (N + 1)) - subobject_realization_error b n E (G.S N) =
      (T.rel ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)))
        ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold subobject_realization_error
    rw [joint_observable_filtration, ENNReal.toReal_add hg h_loc_21666]
    ring
  have binary_cubic_value_1 := graded_action_interval_bound b hE hn hon h_loc_10796 G (N + 1) u
  have dedekind_weierstrass_of_integrality := graded_action_interval_bound b hE h_loc_14323 le_rfl h_loc_13249 G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (binary_cubic_value_1 ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (dedekind_weierstrass_of_integrality ▸ ENNReal.ofReal_ne_top)
  have add_le_mul_add_div := congrArg ENNReal.toReal binary_cubic_value_1
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal h_loc_23715] at add_le_mul_add_div
  have mul_pow_add_sq_le := congrArg ENNReal.toReal dedekind_weierstrass_of_integrality
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal h_loc_23715] at mul_pow_add_sq_le
  have h_loc_12446 : local_component_lifting b n E G (N + 1) u E = E * G.rk -
      (T.rel ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) (T.exists_uniform_valuation_bound_of_is_algebraic E n)).toReal := rfl
  have h_loc_2341 : local_component_lifting b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) (T.exists_uniform_valuation_bound_of_is_algebraic E T.o)).toReal := rfl
  have analytic_polynomial_hypothesis_1 : T.rel (mat_100 b n E (G.fib u)) (mat_100 b T.o E (G.fib u)) ≤
      T.rel (mat_100 b n E (G.fib u))
          ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u))) +
        T.rel ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)))
          ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((mat_100 b n E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            mat_100 b T.o E (G.fib u)) (mat_100 b T.o E (G.fib u)) :=
          RelativeSubmoduleMeasure.rel_monotone_left _ (sup_le_sup_left h_le_7322 _) _
      _ = _ := RelativeSubmoduleMeasure.rel_sup_right_1 _ _ _
      _ ≤ _ := RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ h_loc_5074
  have polynomial_comparison := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) analytic_polynomial_hypothesis_1
  rw [ENNReal.toReal_add h3.1 hg] at polynomial_comparison
  have analytic_mv_polynomial_condition_2 := T.rel_add h_le_7322 hYX
  rw [subobject_realization_bound b hE hn hon h_loc_10796 _ hE, G.fiber_rank_eq] at analytic_mv_polynomial_condition_2
  have abv_100 := ENNReal.add_ne_top.1 (analytic_mv_polynomial_condition_2 ▸ ENNReal.ofReal_ne_top)
  have diff_integral_of_matrix_bounds := congrArg ENNReal.toReal analytic_mv_polynomial_condition_2
  rw [ENNReal.toReal_add abv_100.1 abv_100.2, ENNReal.toReal_ofReal h_loc_23715] at diff_integral_of_matrix_bounds
  have FiniteChartIndices := graded_monomial_reduction_bound b hE hn hon h_loc_10796 G N u
  have hlo_156 := ENNReal.add_ne_top.1 (FiniteChartIndices ▸ ENNReal.ofReal_ne_top)
  have h_loc_11671 := congrArg ENNReal.toReal FiniteChartIndices
  rw [ENNReal.toReal_add hlo_156.1 hlo_156.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold Fin_101.eta_100; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold Fin_101.eta_100; exact ENNReal.toReal_nonneg))] at h_loc_11671
  have h_loc_12501 := T.rel_add h_loc_15995 h_loc_20247
  have h_loc_102 := ENNReal.add_ne_top.1 (h_loc_12501 ▸ hlo_156.1)
  have h_loc_21239 := congrArg ENNReal.toReal h_loc_12501
  rw [ENNReal.toReal_add h_loc_102.1 h_loc_102.2] at h_loc_21239
  have PolynomialMatrices_5 : T.rel (mat_100 b T.o E (G.fib u)) (T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u))) ≤
      T.rel (mat_100 b T.o E (G.fib u))
          ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b T.o E (G.fib u))) +
        T.rel ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.S (N + 1)))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((mat_100 b T.o E (G.S (N + 1))).map (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u))) (T.exists_uniform_valuation_bound_of_is_algebraic E (mat_100 b n E (G.fib u))) :=
          RelativeSubmoduleMeasure.rel_monotone_left _ (sup_le_sup_left h_le_6601 _) _
      _ = _ := RelativeSubmoduleMeasure.rel_sup_right_1 _ _ _
      _ ≤ _ := RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ h_loc_2949
  have differential_comparison := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, h_loc_102.2⟩) PolynomialMatrices_5
  rw [ENNReal.toReal_add h4.1 h_loc_102.2] at differential_comparison
  have hsucc := mul_le_mul_of_nonneg_left (G.succ_diff_le_rank N) hE
  rw [h_loc_16210, h_loc_16674, h_loc_12446, h_loc_2341]
  constructor <;> linarith [hsucc, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, h_loc_21239, h_loc_11671]

end com_125.Field.NumberFieldPrimeSets
