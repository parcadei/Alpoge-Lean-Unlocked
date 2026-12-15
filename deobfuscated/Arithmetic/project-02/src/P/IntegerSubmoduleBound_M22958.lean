import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

private theorem finrank_le_of_map_le {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem integer_submodule_bound : residue_set_of_interpolation_and_comparison := by
  intro cl hI h_arg_6179 k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have h_lt_599 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
  have : FiniteDimensional k (galois_double_theta_translate k E) := cl.field_algebra_condition_18 k F E
  have hLE := cl.field_algebra_condition_16 k F E (by omega)
  obtain ⟨h_loc_1469, h_finite_29⟩ := (hI k F F (galois_double_theta_translate k E)).2 (galois_double_theta_translate k E)
  have : FiniteDimensional k (box (galois_double_theta_translate k E) (galois_double_theta_translate k E)) := h_finite_29 inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (galois_double_theta_translate k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 7 + m * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).finrank_adjoin_le_card_of_galois_labels = 8 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 8 + m * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) := by
      rw [support_partial_degree_add, support_partial_degree_add, galois_rank_mul, cl.algebraic_extension_condition_2 k F X, hE]
      ring
    rw [cl.field_algebra_condition_16 k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * prime_matrix_condition_of_siegel_geometry k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1) * (9 * prime_matrix_condition_of_siegel_geometry k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [eq_zero_of_valuation_independence, inf_top_eq, h_loc_1469]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D (m + 1) =
          (box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D m) ⊓ LinearMap.ker (exists_congruent_lift_of_small_coordinates X.D m) := by
        rw [filtration_inf_ker, inf_assoc]
      have is_unit_of_matrix_base_change : (box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D m).map (exists_congruent_lift_of_small_coordinates X.D m) ≤ galois_double_theta_translate k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (h_arg_6179 k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (galois_double_theta_translate k (E + E + (m : ℤ) • X.K)) := cl.field_algebra_condition_18 k F _
      have hst := finrank_le_of_map_le (box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D m) (exists_congruent_lift_of_small_coordinates X.D m) _ is_unit_of_matrix_base_change
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D m) : ℤ) ≤
          finrank k ↥(box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D (m + 1)) + finrank k (galois_double_theta_translate k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1) * (9 * prime_matrix_condition_of_siegel_geometry k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1) * (9 * prime_matrix_condition_of_siegel_geometry k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 7 + m * (2 * prime_matrix_condition_of_siegel_geometry k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1) * (9 * prime_matrix_condition_of_siegel_geometry k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (galois_double_theta_translate k E) (galois_double_theta_translate k E) ⊓ exists_computable_phase_bound X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
