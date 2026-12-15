module

public import P.ExistsBaseCoordinatesOfGaloisStableLin_M75220
public import P.ConePairingEq_M89077
public import P.PairingActionInvariant_M21962
public import P.ResidueMapPreservesInvariants_M93060
public import P.MapToResidueFieldSmul_M56492

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem residue_algebra_map_mul (t : ℝ≥0) (x : h.W.M.F) : S.dist_le_of_rare_residue_error (t • x) = t • S.dist_le_of_rare_residue_error x := S.res.map_to_residue_field_smul_2 t x

theorem tendsto_normalized_residue_value (x : h.W.M.F) : isi_100 (S.dist_le_of_rare_residue_error x) = isi_100 x := (S.res.residue_map_preserves_invariants x).2

theorem residue_distance_le (x x' : h.W.M.F) : dist (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error x') ≤ dist x x' := S.res.dist_residue_map_le_1 x x'

theorem bilinear_form_error_bound (x x' : h.W.M.F) :
    dist (S.dist_le_of_rare_residue_error (x ⊞₂ x')) (S.dist_le_of_rare_residue_error x ⊞₂ S.dist_le_of_rare_residue_error x') ^ 2 ≤ 2 * (matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error x') - matrix_family_bilinear_form x x') := by
  have := lifted_pairing_bound S.res x x'
  rwa [Mri_100.bilinear_form_centered (Fin_101.weight_integral_eq_double_sum.trans S.res.diagonal_eq_one_1), Mri_100.bilinear_form_centered (Fin_101.weight_integral_eq_double_sum.trans h.W.mass),
    (S.res.residue_map_preserves_invariants x).1, (S.res.residue_map_preserves_invariants x').1, sub_sub_sub_cancel_right] at this

theorem cone_sum_le_add (x y : h.W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have := dist_translate_scaled_sum x y 0 0
  rwa [box_zero_eq_top] at this

theorem bilinear_form_residue_map {v : S.R.F} {g : residue_coordinate_space} (wed_100 : g • v = v) (x : h.W.M.F) :
    matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (g • x)) = matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error x) := by
  rw [compatible_valuation_smul S, ← bilinear_form_smul_invariant_1 g v (S.dist_le_of_rare_residue_error x), wed_100]

theorem indep_of_invariant_pairs {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : configuration_permutation_subgroup prime_measure_index) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_loc_99 : (y, u) ∈ 𝒢) (h_le_2894 : mem_polar_cone_1 y) {I I' : Finset prime_measure_index} (hd : Disjoint I I') (h_loc_6290 : supported_on_variables I y)
    (h_le_6277 : supported_on_variables I' z) (v : S.R.F) (h_loc_17819 : supported_on_variables I' v) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (h_loc_2028 : 2 * N * (isi_100 y + isi_100 z) ≤ ρ)
    (h_le_1430 : BoundedProductRing h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_le_1608 : BoundedProductRing h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (y ⊞₂ z)) v ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error z) v + isi_100 v * (isi_100 y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.is_dense_of_hypotheses
  obtain ⟨F⟩ := finsupp_dual_coordinate_relation hd h_loc_6290
  set o := γ / (4 * N * ρ) with h_arg_12447
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ isi_100 y := dist_nonneg
  have h_loc_8439 : 0 ≤ isi_100 z := dist_nonneg
  have height_cons_one_le_sum : 0 ≤ isi_100 v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) h_loc_2028
  have ho : 0 ≤ o := by positivity
  have h_loc_9471 : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [h_arg_12447, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have h_lt_1033 : N * isi_100 y ≤ ρ / 2 := by nlinarith [mul_nonneg lie_103.le h_loc_8439]
  have hzρ : N * isi_100 z ≤ ρ / 2 := by nlinarith [mul_nonneg lie_103.le hy0]
  have h_loc_18029 : projective_point_field_condition h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 h_loc_8439]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have h_loc_14816 : BoundedProductRing h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := h_le_1608
    exact ⟨z₀, h1.mono hr, h2⟩
  have h_mem_1963 : ∀ n : ℕ, isi_100 (F.P n) ≤ n * isi_100 y := by
    intro n
    induction n with
    | zero => simp [DisjointConjugateSupports.sum_filtration_increments_zero_1, isi_100]
    | succ n ih =>
      rw [DisjointConjugateSupports.partial_sum_succ_2]
      calc isi_100 (F.P n ⊞₂ F.c n) ≤ isi_100 (F.P n) + isi_100 (F.c n) := cone_sum_le_add _ _
        _ ≤ n * isi_100 y + isi_100 y := by rw [F.integrality_test_coeff_eq]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * isi_100 y := by push_cast; ring
  have h_loc_21451 : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    intro n t
    rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, (F.cone_of_nonnegative_family h_le_2894 n).1.mul_volume_ball_le_lintegral_of_circle_average, hz]; simp
  have h_loc_18716 : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → projective_point_field_condition h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨h_loc_21451 n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc isi_100 (F.P n ⊞₂ t • z) ≤ isi_100 (F.P n) + isi_100 (t • z) := cone_sum_le_add _ _
      _ ≤ n * isi_100 y + t * isi_100 z := by rw [gauss_valuation_smul]; linarith [h_mem_1963 n]
      _ ≤ N * isi_100 y + N * isi_100 z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht h_loc_8439]
      _ ≤ ρ := by linarith
  have h_loc_1063 : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.P n ⊞₂ t • z)) (S.dist_le_of_rare_residue_error z) ≤ t * isi_100 z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [DisjointConjugateSupports.sum_filtration_increments_zero_1, zero_box_add, residue_algebra_map_mul, bilinear_form_smul_left, pairing_self_eq_norm_sq, tendsto_normalized_residue_value]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel h_le_2894 h_le_6277 n t]
      have hap : quadruple_pair_condition h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjoint_stage_blocks n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.support_condition n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.supported_add_smul_union h_le_2894 h_le_6277 n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact h_le_6277.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_loc_99) (F.P n ⊞₂ t • z) z
        (h_loc_18716 n t (by omega) ht) h_loc_18029 hap o ho h_loc_14816
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_loc_3471 : ∀ n : ℕ, 1 ≤ n → n < N →
      matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.s z n)) (S.dist_le_of_rare_residue_error (F.a z n)) ≤ n * (isi_100 z ^ 2 + ε) := by
    intro n hn1 hnN
    have form_nonneg_of_mem : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have h_loc_22687 : projective_point_field_condition h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, Mri_100.residue_weight_eq_succ]; unfold DisjointConjugateSupports.s; rw [h_loc_21451]; simp
      · rw [hm, gauss_valuation_smul]
        unfold DisjointConjugateSupports.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * isi_100 (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * isi_100 y + n * isi_100 z) := by
              gcongr
              calc _ ≤ isi_100 (F.P n) + isi_100 ((n : ℝ≥0) • z) := cone_sum_le_add _ _
                _ ≤ _ := by rw [gauss_valuation_smul]; push_cast; linarith [h_mem_1963 n]
          _ = isi_100 y + isi_100 z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have h_loc_7526 : BoundedProductRing h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.bounded_product_ring_average h_le_1430 h_le_1608 hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : quadruple_pair_condition h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjoint_stage_blocks n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.support_condition n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact h_le_6277.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (supported_box_cone_and_closed _).1.smul _ _ (F.supported_add_smul_union h_le_2894 h_le_6277 n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_loc_99) z m h_loc_18029 h_loc_22687 hap (2 * o) (by positivity) h_loc_7526
    have h2 := h_loc_1063 n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, residue_algebra_map_mul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (S.dist_le_of_rare_residue_error z)] at h1
    change matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.dist_le_of_rare_residue_error z) ≤ _ at h2
    unfold DisjointConjugateSupports.a DisjointConjugateSupports.s
    rw [matrix_family_pairing_comm]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold DisjointConjugateSupports.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.c n ⊞₂ z)) (S.dist_le_of_rare_residue_error (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ isi_100 z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.dist_le_of_rare_residue_error z) ≤ isi_100 z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * isi_100 z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.c n ⊞₂ z)) (S.dist_le_of_rare_residue_error (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.c n ⊞₂ z)) (S.dist_le_of_rare_residue_error (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (isi_100 z ^ 2 + ε) := by gcongr
  set pair_eq_code_of_equality := matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (y ⊞₂ z)) with eq_zero_of_rat_mul_integral
  have period_pairing_add_left_1 : ∀ n : ℕ, matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.a z n)) = pair_eq_code_of_equality := by
    intro n
    rw [F.mem_closure_of_inverse_and_coordinates h_le_6277 n, bilinear_form_residue_map S (F.exists_base_coordinates_of_galois_stable_line h_loc_17819 n)]
  set κ := isi_100 v * √(ε / 2) with hκ
  have h_loc_8506 : 0 ≤ κ := by positivity
  have aev_102 : ∀ (q : ℝ≥0) (x : h.W.M.F), matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (q • x)) = q * matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error x) := by
    intro q x
    rw [residue_algebra_map_mul, matrix_family_bilinear_form_smul_right]
  have exists_square_parameter_configuration : ∀ n : ℕ, 1 ≤ n → n < N →
      matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z n)) + pair_eq_code_of_equality - (n + 1) * κ ≤ matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have tangent_size_one_of_height_axioms : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have tan_101 : 0 ≤ (q : ℝ) := q.2
    have h_le_4618 : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.partial_sum_succ h_le_2894 h_le_6277 n, smul_metric_cone_box]
    have hD : dist (S.dist_le_of_rare_residue_error (q • F.s z n ⊞₂ q • F.a z n)) (S.dist_le_of_rare_residue_error (q • F.s z n) ⊞₂ S.dist_le_of_rare_residue_error (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := bilinear_form_error_bound S (q • F.s z n) (q • F.a z n)
      rw [residue_algebra_map_mul, residue_algebra_map_mul, bilinear_form_smul_invariant, bilinear_form_smul_invariant, F.partial_sum_pairing_eq_mul_sq h_le_2894 h_le_6277 n] at h1
      have h2 := h_loc_3471 n hn1 hnN
      rw [residue_algebra_map_mul S q (F.s z n), residue_algebra_map_mul S q (F.a z n)]
      have h3 : dist (S.dist_le_of_rare_residue_error (q • F.s z n ⊞₂ q • F.a z n)) (q • S.dist_le_of_rare_residue_error (F.s z n) ⊞₂ q • S.dist_le_of_rare_residue_error (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (F.s z n)) (S.dist_le_of_rare_residue_error (F.a z n)) - q * q * (n * isi_100 z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (isi_100 z ^ 2 + ε)) - q * q * (n * isi_100 z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (q • F.s z n) ⊞₂ S.dist_le_of_rare_residue_error (q • F.a z n)) - κ ≤ matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (pairing_sub_profile_bound v (S.dist_le_of_rare_residue_error (q • F.s z n ⊞₂ q • F.a z n))
        (S.dist_le_of_rare_residue_error (q • F.s z n) ⊞₂ S.dist_le_of_rare_residue_error (q • F.a z n)))
      have h2 : isi_100 v * dist (S.dist_le_of_rare_residue_error (q • F.s z n ⊞₂ q • F.a z n)) (S.dist_le_of_rare_residue_error (q • F.s z n) ⊞₂ S.dist_le_of_rare_residue_error (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD height_cons_one_le_sum
      linarith [h1.1]
    have hB := pairing_box_add_of_opposite v (S.dist_le_of_rare_residue_error (q • F.s z n)) (S.dist_le_of_rare_residue_error (q • F.a z n))
    rw [aev_102, aev_102, period_pairing_add_left_1] at hB
    rw [aev_102] at hA
    have H : (q : ℝ) * matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z n)) + q * pair_eq_code_of_equality - κ ≤ q * matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z (n + 1)))) = matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), tangent_size_one_of_height_axioms, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z n)) + q * pair_eq_code_of_equality - κ) =
        matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z n)) + pair_eq_code_of_equality - (n + 1) * κ := by
      linear_combination (matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z n)) + pair_eq_code_of_equality) * tangent_size_one_of_height_axioms
    linarith
  have h_le_7551 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * pair_eq_code_of_equality - (n : ℝ) ^ 2 * κ ≤ matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.scalar_eq_one_of_eval_eq z, period_pairing_add_left_1]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := exists_square_parameter_configuration n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) h_loc_8506
      push_cast
      nlinarith
  have h_loc_23878 := h_le_7551 N hN le_rfl
  have h_loc_20506 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_loc_19003 : (N : ℝ) ≠ 0 := lie_103.ne'
  set index_mem := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have h_le_7404 : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ h_loc_20506, one_smul]
  have hdist : dist index_mem z ≤ isi_100 y / √N := le_of_eq <| by
    have e := F.scaled_norm_sq_eq_mul h_le_2894 h_le_6277 N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * isi_100 y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist index_mem z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [h_le_7404]
      _ = (N : ℝ)⁻¹ * (√N * isi_100 y) := by rw [MetricCone.dist_smul_smul, e2]; simp
      _ = √N / N * isi_100 y := by ring
      _ = isi_100 y / √N := by rw [Real.sqrt_div_self']; ring
  have height_linear_forms_le : matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error index_mem) ≤ matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error z) + isi_100 v * (isi_100 y / √N) := by
    have h1 := pairing_sub_le_dist_mul_norm v (S.dist_le_of_rare_residue_error index_mem) (S.dist_le_of_rare_residue_error z)
    have h2 : isi_100 v * dist (S.dist_le_of_rare_residue_error index_mem) (S.dist_le_of_rare_residue_error z) ≤ isi_100 v * (isi_100 y / √N) :=
      mul_le_mul_of_nonneg_left ((residue_distance_le S index_mem z).trans hdist) height_cons_one_le_sum
    linarith
  have hei_109 : pair_eq_code_of_equality - N * κ ≤ matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error index_mem) := by
    rw [hmN, aev_102]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc pair_eq_code_of_equality - N * κ = (N : ℝ)⁻¹ * (N * pair_eq_code_of_equality - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * matrix_family_bilinear_form v (S.dist_le_of_rare_residue_error (F.s z N)) := by gcongr
  have h_le_1871 : N * κ ≤ isi_100 v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (isi_100 v * √(ε / 2)) ≤ N * (isi_100 v * (4 * √(N * γ))) := by gcongr
      _ = isi_100 v * (4 * N * √(N * γ)) := by ring
  rw [matrix_family_pairing_comm, matrix_family_pairing_comm (S.dist_le_of_rare_residue_error z)]
  linarith

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8
