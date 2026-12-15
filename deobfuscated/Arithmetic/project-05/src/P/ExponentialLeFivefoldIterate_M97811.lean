module
public import P.IsDedekindBound_M41487

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

private theorem exponential_le_fivefold_iterate {G : ℕ → ℕ} (h : Num_100 G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.add_two_le_majorant_1 g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.mat_101 (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.mat_101 ha (h.up (h.le_iterate_of_growth 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.lev_100 hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.mat_101 (h.up (h.two_pow_succ_le_of_scale_separation (h.le_iterate_of_growth 1 g)) (by norm_num)) hc

theorem polynomial_number_field_estimate : dedekind_finiteness_condition_1 := by
  intro G G' hG scaled_root_bound height_bound_prod g F _ _ P Q hP hPb hQ hQP
  have exists_weighted_homogeneous_monic_relation : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨exists_weighted_homogeneous_monic_relation.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have h_monic_17 : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have h_loc_16921 : aeval r Q = 0 := by
      rw [mem_roots h_monic_17.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have h_le_7967 : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [h_loc_16921]
    exact scaled_root_bound F L P g g r hP hPb.1 hPb.2 h_le_7967
  have hcoeff := height_bound_prod L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic h_monic_17, coeff_map, height_algebra_map] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact exists_weighted_homogeneous_monic_relation
  have log_height_nat_cast_le_finrank_mul : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (exponential_le_fivefold_iterate hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast log_height_nat_cast_le_finrank_mul

end Corollaries_1.NumberFieldPolynomials_4
