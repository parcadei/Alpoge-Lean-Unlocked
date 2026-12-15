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
  rintro _ ⟨x, hx, rfl⟩
  exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (witt_action_add t t' x).symm⟩

theorem map_le_sup_of_congruence {ℓ : ℕ} (hT : T.matrix_measure_condition ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ origin_mem_unit_cone_1 c hc, e]
  refine (map_add_le_sup _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← ring_map_comp_compatible]
  exact map_monomial_1 _ ((map_monomial_1 _ hY).trans (map_pow_le_pow_1 _ _))

theorem principal_basis_power_measure (hI : T.PrincipalPartBasis I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) + T.rel Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) = ENNReal.ofReal (q * T.exi_111 I) := by
  have e : T.rel Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) = T.rel Y (T.exists_uniform_valuation_bound_of_is_algebraic q I) :=
    T.rel_eq_of_inf_eq (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.rel_sup_right_1 Y, ← T.rel_add le_sup_right (sup_le hY (polynomial_matrix_compatibility.principal_part_shift_le_self hI hq)),
    polynomial_matrix_compatibility.principal_part_measure_formula hI hq]

theorem relation_sup_eq (hI : T.PrincipalPartBasis I) (hI' : T.PrincipalPartBasis I') (hr : T.exi_111 I = T.exi_111 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι) = Y' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) = T.rel I' (Y' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I') := by
  have e := principal_basis_power_measure hI hY hq
  have e' := principal_basis_power_measure hI' hY' hq
  have fin : T.rel Y' (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.rel_sup_right_1 Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)), h, T.rel_sup_right_1, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem relative_measure_multiple_le (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n * q) I) ≤ n * T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) := by
  induction n with
  | zero => simp [T.ree_100, zero_stage_eq_self hI]
  | succ n ih =>
    have linear_functional_bound_of_thresholds : T.rel (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n * q) I) (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I) := by
      have hC : Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q I ∈ T.C ι := (T.C ι).sup_mem hY (T.iterate_mem_ratio_closure _ _ hI)
      rw [T.rel_sup_left_of_le le_sup_left, ← rel_transform_eq (n * q) hI hC, transform_sup _ hY (T.iterate_mem_ratio_closure _ _ hI), ← matrix_pow_prod_add_single _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.rel_antitone_right_1 _ (sup_le_sup_right (T.ackermann_iterate_bound _ (by positivity) Y hY) _)
    refine (T.rel_triangle_1 _ (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih linear_functional_bound_of_thresholds

theorem relative_measure_chain_bound {H : ℕ → T.Sub ι} (pure : ∀ i, T.PrincipalPartBasis (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.exists_uniform_valuation_bound_of_is_algebraic q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.exi_111 (H 0)) ≤ ENNReal.ofReal (q * T.exi_111 (H n)) := by
  induction n with
  | zero => rw [T.ree_100 h₀, zero_add]
  | succ n ih =>
    have linear_functional_bound_of_thresholds := principal_basis_power_measure (pure (n + 1)) (mono n) hq
    rw [polynomial_matrix_compatibility.relative_measure_eq_scaled_rank (pure n) hq] at linear_functional_bound_of_thresholds
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q (H (n + 1))) :=
      T.rel_antitone_right_1 _ (sup_le le_sup_left (step n))
    have h₂ := T.rel_triangle_1 (H (n + 1)) (H n ⊔ Z) Z
    rw [T.rel_sup_right_1] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans linear_functional_bound_of_thresholds.le

end Ari_102.PolynomialMatrixMethods
