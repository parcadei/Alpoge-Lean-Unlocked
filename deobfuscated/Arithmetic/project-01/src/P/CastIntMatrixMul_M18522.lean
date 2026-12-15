import P.NumField_ENNReal_M46522
import P.ImageTopEqPower_M06192
import P.RelativeValueMapBound_M96933
import P.CastIntMatrixSub_M26499
import P.EquivMatrixMulSymm_M20321
import P.LinearFormMatrixEntry_M89775
import P.HasSumLogPrimeMulValuation_M39212

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeDecomposition_1
open w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

theorem nat_abs_pow_mul_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem first_transform_entry_bound {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (weighted_atlas_transform.bidiagonal_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold weighted_atlas_transform.bidiagonal_matrix
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := nat_abs_pow_mul_le hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem second_transform_entry_bound {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (weighted_atlas_transform.reverse_bidiagonal_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold weighted_atlas_transform.reverse_bidiagonal_matrix
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := nat_abs_pow_mul_le hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : MaskedCoefficientBounds) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix A.F (s * t) = cast_int_matrix A.F s * cast_int_matrix A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem cast_smul_one_matrix [DecidableEq ι] (q : ℤ) : cast_int_matrix A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_integer_matrix_comp [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (cast_int_matrix A.F l)).map (cast_int_matrix A.F t) = S := by
  rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul, h, cast_smul_one_matrix,
    int_102.Sub.map_unit_smul (Int.cast_ne_zero.2 hq).isUnit, int_102.Sub.map_one_1]

theorem map_matrix_inf [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (cast_int_matrix A.F l) ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← int_102.Sub.map_inf_comap, int_102.Sub.matrix_pullback_comp, ← cast_int_matrix_mul, h, cast_smul_one_matrix,
    int_102.Sub.matrix_map_unit_smul (Int.cast_ne_zero.2 hq).isUnit, int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq, int_102.Sub.map_bot_1]

theorem matrix_difference_preimage_bottom [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (cast_int_matrix A.F l) ≤ int_102.Sub.exi_108 (cast_int_matrix A.F t - cast_int_matrix A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [int_102.Sub.map_le_iff_le_comap_1, int_102.Sub.matrix_pullback_comp, ← is_inert_prime.cast_int_matrix_sub, ← cast_int_matrix_mul, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show cast_int_matrix A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    int_102.Sub.matrix_preimage_zero]
  exact le_top

theorem generated_sublattice_valuation_bound [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F l))) :
    padicValInt ℓ q * Fin_101.eta_100 S ≤ (A.B.local_matrix_error ℓ t (S.map (cast_int_matrix A.F l))).toReal := by
  have eva_108 : A.B.local_matrix_error ℓ t (S.map (cast_int_matrix A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have exists_bounded_automorphy_factor_1 : (S.map (cast_int_matrix A.F l)).map (cast_int_matrix A.F s) = S := by
    simpa using map_integer_matrix_comp A one_ne_zero (by rw [hs, one_smul]) S
  have e := inert_prime_of_arithmetic_condition arithmetic_prime_property A ℓ t (q • s) (S.map (cast_int_matrix A.F l)) (matrix_difference_preimage_bottom A h hs S)
  rw [e, local_pairing_int_smul_of_prime arithmetic_prime_property A ℓ q s _ hq, exists_bounded_automorphy_factor_1] at eva_108 ⊢
  rw [ENNReal.toReal_add (fun h' => eva_108 (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem rank_log_scalar_bound [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F l))) :
    Fin_101.eta_100 S * Real.log |(q : ℝ)| ≤ A.B.local_component_lifting t (S.map (cast_int_matrix A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.local_matrix_error ℓ t (S.map (cast_int_matrix A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((has_sum_log_prime_mul_valuation q).mul_left (Fin_101.eta_100 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (generated_sublattice_valuation_bound A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mul_le_successive_difference (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem matrix_entry_bound_of_scaled_inverse (h_arg_12820 : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toNormalizedMeasureAction.GeneratedSublattice S) :
    A.dg.deg (S.map (cast_int_matrix A.F l)) ≤ A.dg.deg S - Fin_101.eta_100 S * Real.log (c.natAbs : ℝ) + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) := by
  have hX : A.B.toNormalizedMeasureAction.GeneratedSublattice (S.map (cast_int_matrix A.F l)) := int_102.GeneratedSublattice.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_arg_12820 A t (S.map (cast_int_matrix A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [map_matrix_inf A hq h, map_integer_matrix_comp A hq h, (prime_splitting_condition_holds A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := rank_log_scalar_bound A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := mul_le_successive_difference e (L := Fin_101.eta_100 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [int_102.Sub.sub_eq_of_is_empty S ⊥, Fin_101.bottom_weight_eq_zero]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end PrimeDecomposition_1

open PrimeDecomposition_1 in
theorem finite_analytic_estimate : ∀ (_ : w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.has_analytic_bound), arithmetic_prime_hypothesis := by
  intro h_arg_12820 A p e S hcop hS
  obtain ⟨s, hs⟩ := weighted_atlas_transform.exists_left_inverse_linear_form_mul hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := matrix_entry_bound_of_scaled_inverse A h_arg_12820 hc hs (weighted_atlas_transform.left_inverse_mul_linear_form_eq_alpha_power _ _ e)
      (first_transform_entry_bound le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := matrix_entry_bound_of_scaled_inverse A h_arg_12820 hc hs (weighted_atlas_transform.right_minor_mul_linear_form_eq_beta_power _ _ e)
      (second_transform_entry_bound (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
