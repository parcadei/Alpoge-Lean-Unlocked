module
public import P.Bounded_M58991
public import P.ExistsGroupFactorization_M64209
public import P.BasePowMono_M19577

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Ari_102.PolynomialMatrixMethods
open int_102 int_102.Sub Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem map_add_le_sup {R : Type} [CommRing R] {M : int_102.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (arithmeticAction_1 M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [witt_action_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_le_sup_of_congruence {ℓ : ℕ} (hT : T.matrix_measure_condition ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.matrix_mem_1 _ _ origin_mem_unit_cone_1
  rw [ht]
  refine (map_add_le_sup _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [ring_map_comp_compatible]; exact map_monomial_1 _ hY
    _ = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c) (T.o.pow κ) := (transform_le_transform_iff _ hO origin_mem_unit_cone_1).2 (map_pow_le_pow_1 _ T.o)

theorem principal_basis_power_measure (hI : T.PrincipalPartBasis I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) + T.rel Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) = ENNReal.ofReal (q * T.exi_111 I) := by
  have h_mem_156 : T.rel Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) = T.rel (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) (T.exists_uniform_valuation_bound_of_is_algebraic q I) := by
    rw [RelativeSubmoduleMeasure.rel_sup_right_1]
    refine RelativeSubmoduleMeasure.rel_eq_of_inf_eq _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [h_mem_156, ← T.rel_add le_sup_right (sup_le hY (T.ackermann_iterate_bound q hq I hI.1)), polynomial_matrix_compatibility.principal_part_measure_formula hI hq]

theorem relation_sup_eq (hI : T.PrincipalPartBasis I) (hI' : T.PrincipalPartBasis I') (hr : T.exi_111 I = T.exi_111 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι) = Y' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) = T.rel I' (Y' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I') := by
  have e := principal_basis_power_measure hI hY hq
  have e' := principal_basis_power_measure hI' hY' hq
  rw [← RelativeSubmoduleMeasure.rel_sup_right_1 _ Y, h, RelativeSubmoduleMeasure.rel_sup_right_1, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem relative_measure_multiple_le (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n * q) I) ≤ n * T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) := by
  induction n with
  | zero => simp [zero_stage_eq_self hI, T.ree_100 le_sup_right]
  | succ n ih =>
    have h_loc_18028 : T.exists_uniform_valuation_bound_of_is_algebraic q I ∈ T.C ι := T.iterate_mem_ratio_closure q I hI
    have h_loc_11389 : T.rel (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n * q) I) (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) := by
      rw [RelativeSubmoduleMeasure.rel_sup_left_of_le _ le_sup_left,
        ← rel_transform_eq ((n : ℝ) * q) hI ((T.C ι).supClosed hY h_loc_18028),
        transform_sup _ hY h_loc_18028, show T.exists_uniform_valuation_bound_of_is_algebraic ((n + 1 : ℕ) * q) I = T.exists_uniform_valuation_bound_of_is_algebraic (n * q) (T.exists_uniform_valuation_bound_of_is_algebraic q I) by
          rw [← matrix_pow_prod_add_single _ _ hI]; push_cast; ring_nf]
      exact RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ (sup_le_sup_right (T.ackermann_iterate_bound _ (by positivity) Y hY) _)
    refine (RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _).trans ((add_le_add ih h_loc_11389).trans_eq ?_)
    push_cast; ring

theorem relative_measure_chain_bound {H : ℕ → T.Sub ι} (pure : ∀ i, T.PrincipalPartBasis (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.exists_uniform_valuation_bound_of_is_algebraic q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.exi_111 (H 0)) ≤ ENNReal.ofReal (q * T.exi_111 (H n)) := by
  induction n with
  | zero => rw [T.ree_100 h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) = ENNReal.ofReal (q * T.exi_111 (H n)) := by
      rw [← T.rel_inf_right, (pure n).2.2 q hq, polynomial_matrix_compatibility.principal_part_measure_formula (pure n) hq]
    have e := principal_basis_power_measure (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (RelativeSubmoduleMeasure.rel_triangle_1 _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [RelativeSubmoduleMeasure.rel_sup_right_1, add_assoc]
    exact add_le_add (RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ (sup_le le_sup_left (step n))) ih

end Ari_102.PolynomialMatrixMethods
