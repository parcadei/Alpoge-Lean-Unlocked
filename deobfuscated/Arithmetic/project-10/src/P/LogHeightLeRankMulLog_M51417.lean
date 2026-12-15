module
public import P.ExistsValuationAdaptedCoordinates_M25699
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open Polynomial NumberField Height Module

theorem norm_root_le_max_sum {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K) {z : K}
    (h : z ^ n + ∑ k : Fin n, c k * z ^ (k : ℕ) = 0) : ‖z‖ ≤ max 1 (∑ k : Fin n, ‖c k‖) := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hS : ∑ k : Fin n, ‖c k‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  cases n with
  | zero => simp at h
  | succ m =>
    have heq : z ^ (m + 1) = -∑ k : Fin (m + 1), c k * z ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
    have hle : ‖z‖ ^ (m + 1) ≤ (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖∑ k : Fin (m + 1), c k * z ^ (k : ℕ)‖ := by rw [← norm_pow, heq, norm_neg]
        _ ≤ ∑ k : Fin (m + 1), ‖c k * z ^ (k : ℕ)‖ := norm_sum_le _ _
        _ = ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ (k : ℕ) := by simp [norm_mul, norm_pow]
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ m := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp k.isLt))
              (norm_nonneg _)
        _ = (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by rw [Finset.sum_mul]
    have hpos : 0 < ‖z‖ ^ m := pow_pos (lt_trans zero_lt_one h1) _
    have hlt' : (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m < ‖z‖ ^ (m + 1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hS hpos
    linarith

theorem monic_eval_eq_pow_add_sum {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic) {n : ℕ}
    (hn : p.natDegree = n) (x : R) : p.eval x = x ^ n + ∑ k : Fin n, p.coeff k * x ^ (k : ℕ) := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  simp [eval_finset_sum, Finset.sum_range]

theorem nat_abs_constant_coeff_le_height {σ : Type} (P : MvPolynomial σ ℤ) :
    (MvPolynomial.constantCoeff P).natAbs ≤ coefficient_height P := by
  rw [MvPolynomial.constantCoeff_eq]
  unfold coefficient_height
  by_cases h : P.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

theorem constant_coeff_map_eq_aeval_zero (f : Fin 0 → ℚ) :
    (algebraMap ℤ ℚ).comp MvPolynomial.constantCoeff = (MvPolynomial.aeval f).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => i.elim0)
  simp

theorem abs_cast_le_of_nat_abs_le {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : |(z : ℝ)| ≤ N := by
  have h' : |z| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast h'

theorem aeval_left_mul_charpoly {F : Type} [Field F] [NumberField F] (x : F) :
    aeval x (Algebra.lmul ℚ F x).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ F x)
  rw [aeval_algHom_apply] at h
  have h1 := LinearMap.congr_fun h 1
  simpa using h1

theorem log_height_le_rank_mul_log {F : Type} [Field F] [NumberField F] {y : F} (hy : IsIntegral ℤ y)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ v : InfinitePlace F, v y ≤ R) :
    logHeight₁ y ≤ finrank ℚ F * Real.log R := by
  have h2 : ∀ w : FinitePlace F, max (w y) 1 = 1 := fun w => by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one F w.maximalIdeal ⟨y, hy⟩
  have hm : mulHeight₁ y ≤ R ^ finrank ℚ F := by
    rw [NumberField.mulHeight₁_eq]
    simp only [h2, finprod_one, mul_one]
    calc ∏ v : InfinitePlace F, max (v y) 1 ^ v.mult ≤ ∏ v : InfinitePlace F, R ^ v.mult := by
          gcongr with v _
          exact max_le (h v) hR
      _ = R ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ y = Real.log (mulHeight₁ y) := rfl
    _ ≤ Real.log (R ^ finrank ℚ F) := Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ y)) hm
    _ = finrank ℚ F * Real.log R := Real.log_pow _ _

def number_field_integrality_bound (b : ℕ) : ℕ := b * (b + 6) + 1

theorem height_lt_log_bound (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (hd : finrank ℚ F = d) (hX : 2 ≤ X) (hb : d ≤ b) (S : RationalShadowApproximation X b 0 d (projective_coefficient_polynomial d x₀)) :
    AbcStatement_1.ht x₀ < (number_field_integrality_bound b : ℝ) * Real.log X := by
  classical
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  set E : ℝ := (X : ℝ) ^ b with h_loc_18443
  have number_field_polynomial_4 : 1 ≤ E := one_le_pow₀ hX1
  have h_loc_1940 : 0 ≤ E := zero_le_one.trans number_field_polynomial_4
  have hXE : ∀ {z : ℤ}, z.natAbs ≤ X ^ b → |(z : ℝ)| ≤ E := fun h => by
    rw [h_loc_18443]; exact_mod_cast abs_cast_le_of_nat_abs_le h
  have h_loc_16184 : (b : ℝ) ≤ E := by
    rw [h_loc_18443]; exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b))
  have h_loc_4519 : (d : ℝ) ≤ E := (Nat.cast_le.mpr hb).trans h_loc_16184
  have hm : ∀ i : Fin d, ∃ m : ℤ,
      (S.scale : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * projective_coefficient_polynomial d x₀ l = m ∧ |(m : ℝ)| ≤ E * E := by
    intro i
    obtain ⟨h_monic_17, ⟨exists_weighted_homogeneous_monic_relation, h_loc_18716⟩, scaled_root_bound⟩ := S.equation_spec i
    rw [← constant_coeff_map_eq_aeval_zero, ← eval₂_map, ← aeval_def] at scaled_root_bound
    have hpmon : ((S.eqn i).map MvPolynomial.constantCoeff).Monic := h_monic_17.map _
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hpmon scaled_root_bound
    refine ⟨m, by rw [← hm]; simp, ?_⟩
    have h_loc_21052 := scaled_root_bound
    rw [← hm, aeval_def, ← eval_map,
      monic_eval_eq_pow_add_sum (hpmon.map (algebraMap ℤ ℚ)) rfl] at h_loc_21052
    set n := (((S.eqn i).map MvPolynomial.constantCoeff).map (algebraMap ℤ ℚ)).natDegree with hn
    have hnb : n ≤ b := by
      rw [hn, hpmon.natDegree_map, h_monic_17.natDegree_map]; exact exists_weighted_homogeneous_monic_relation
    have hR : (m : ℝ) ^ n + ∑ k : Fin n,
        ((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ) * (m : ℝ) ^ (k : ℕ) = 0 := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) h_loc_21052
      simpa [coeff_map] using h
    have hc := norm_root_le_max_sum _ hR
    simp only [Real.norm_eq_abs] at hc
    have hsum : ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)| ≤ E * E := by
      calc ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)|
          ≤ ∑ _k : Fin n, E :=
            Finset.sum_le_sum fun k _ => hXE ((nat_abs_constant_coeff_le_height _).trans (h_loc_18716 k).2)
        _ = n * E := by simp
        _ ≤ E * E := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hnb).trans h_loc_16184) h_loc_1940
    exact hc.trans (max_le (one_le_mul_of_one_le_of_one_le number_field_polynomial_4 number_field_polynomial_4) hsum)
  choose m parabolic_lie_automorphism_iff_real hmb using hm
  have h_loc_8440 := S.inv.2.1
  set c : Fin d → ℤ := fun l => ∑ i, S.right l (.inr i) * m i with h_arg_12545
  have hc : ∀ l, (S.scale : ℚ) * projective_coefficient_polynomial d x₀ l = (c l : ℚ) := by
    intro l
    have e : ∀ l', ((S.right * S.left) l l' : ℚ) = if l = l' then 1 else 0 := by
      intro l'; rw [h_loc_8440, Matrix.one_apply]; split_ifs <;> simp
    have h1 : projective_coefficient_polynomial d x₀ l =
        ∑ j, (S.right l j : ℚ) * ∑ l', (S.left j l' : ℚ) * projective_coefficient_polynomial d x₀ l' := by
      calc projective_coefficient_polynomial d x₀ l = ∑ l', (if l = l' then (1 : ℚ) else 0) * projective_coefficient_polynomial d x₀ l' := by simp
        _ = ∑ l', ((S.right * S.left) l l' : ℚ) * projective_coefficient_polynomial d x₀ l' := by simp only [e]
        _ = _ := by
          simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
          exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, h_arg_12545, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← parabolic_lie_automorphism_iff_real i]
    ring
  have hcb : ∀ l, |(c l : ℝ)| ≤ E * (E * (E * E)) := by
    intro l
    calc |(c l : ℝ)| = |∑ i, (S.right l (.inr i) : ℝ) * (m i : ℝ)| := by simp [h_arg_12545]
      _ ≤ ∑ i, |(S.right l (.inr i) : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, E * (E * E) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hXE (S.inv.2.2.2 l (.inr i))) (hmb i) (abs_nonneg _) h_loc_1940
      _ = d * (E * (E * E)) := by simp
      _ ≤ E * (E * (E * E)) := mul_le_mul_of_nonneg_right h_loc_4519 (by positivity)
  have h_monic_51 : (Algebra.lmul ℚ F x₀).charpoly.Monic := LinearMap.charpoly_monic _
  have h_loc_24488 : x₀ ^ d + ∑ k : Fin d, algebraMap ℚ F (projective_coefficient_polynomial d x₀ k) * x₀ ^ (k : ℕ) = 0 := by
    have h0 := aeval_left_mul_charpoly x₀
    rw [aeval_def, ← eval_map, monic_eval_eq_pow_add_sum (h_monic_51.map (algebraMap ℚ F))
      (by rw [h_monic_51.natDegree_map, LinearMap.charpoly_natDegree, hd])] at h0
    simpa [coeff_map, projective_coefficient_polynomial] using h0
  have hg0 : (S.scale : F) ≠ 0 := Int.cast_ne_zero.mpr S.scale_ne_zero_and_abs_le.1
  set c' : Fin d → ℤ := fun i => S.scale ^ (d - 1 - (i : ℕ)) * c i with h_arg_2002
  have hcF : ∀ l, (c l : F) = (S.scale : F) * algebraMap ℚ F (projective_coefficient_polynomial d x₀ l) := by
    intro l
    rw [← map_intCast (algebraMap ℚ F), ← hc l, map_mul, map_intCast]
  have hz : ((S.scale : F) * x₀) ^ d + ∑ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) = 0 := by
    have key : ∀ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) =
        (S.scale : F) ^ d * (algebraMap ℚ F (projective_coefficient_polynomial d x₀ i) * x₀ ^ (i : ℕ)) := by
      intro i
      have hi : d - 1 - (i : ℕ) + 1 + (i : ℕ) = d := by have := i.isLt; omega
      calc (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ)
          = (S.scale : F) ^ (d - 1 - (i : ℕ) + 1 + (i : ℕ)) *
              (algebraMap ℚ F (projective_coefficient_polynomial d x₀ i) * x₀ ^ (i : ℕ)) := by
            simp only [h_arg_2002, Int.cast_mul, Int.cast_pow, hcF]
            ring
        _ = _ := by rw [hi]
    rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, mul_pow, ← mul_add, h_loc_24488, mul_zero]
  have hzint : IsIntegral ℤ ((S.scale : F) * x₀) := by
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, C (c' i) * Polynomial.X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simp only [eval₂_add, eval₂_X_pow, eval₂_finset_sum, eval₂_mul, eval₂_C]
    simpa using hz
  set B : ℝ := E * (E ^ b * (E * (E * (E * E)))) with h_arg_4920
  have hB1 : 1 ≤ B := by
    rw [h_arg_4920]
    exact one_le_mul_of_one_le_of_one_le number_field_polynomial_4 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ number_field_polynomial_4)
      (one_le_mul_of_one_le_of_one_le number_field_polynomial_4 (one_le_mul_of_one_le_of_one_le number_field_polynomial_4
        (one_le_mul_of_one_le_of_one_le number_field_polynomial_4 number_field_polynomial_4))))
  have h_loc_6741 : ∀ i, ‖((c' i : ℤ) : ℂ)‖ ≤ E ^ b * (E * (E * (E * E))) := by
    intro i
    rw [Complex.norm_intCast]
    simp only [h_arg_2002, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    refine mul_le_mul ?_ (hcb i) (abs_nonneg _) (pow_nonneg h_loc_1940 _)
    calc |(S.scale : ℝ)| ^ (d - 1 - (i : ℕ)) ≤ E ^ (d - 1 - (i : ℕ)) :=
          pow_le_pow_left₀ (abs_nonneg _) (hXE S.scale_ne_zero_and_abs_le.2) _
      _ ≤ E ^ b := pow_le_pow_right₀ number_field_polynomial_4 (by omega)
  have bounded_specialize_integer_variables : ∀ v : InfinitePlace F, v ((S.scale : F) * x₀) ≤ B := by
    intro v
    rw [← v.norm_embedding_eq]
    have scaled_root_bound : (v.embedding ((S.scale : F) * x₀)) ^ d +
        ∑ i : Fin d, ((c' i : ℤ) : ℂ) * (v.embedding ((S.scale : F) * x₀)) ^ (i : ℕ) = 0 := by
      have h := congrArg v.embedding hz
      simpa using h
    refine (norm_root_le_max_sum _ scaled_root_bound).trans (max_le hB1 ?_)
    calc ∑ i : Fin d, ‖((c' i : ℤ) : ℂ)‖ ≤ ∑ _i : Fin d, E ^ b * (E * (E * (E * E))) :=
          Finset.sum_le_sum fun i _ => h_loc_6741 i
      _ = d * (E ^ b * (E * (E * (E * E)))) := by simp
      _ ≤ B := by rw [h_arg_4920]; exact mul_le_mul_of_nonneg_right h_loc_4519 (by positivity)
  have h_loc_6259 : ∀ v : InfinitePlace F, v (S.scale : F) ≤ E := by
    intro v
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    exact hXE S.scale_ne_zero_and_abs_le.2
  have hgint : IsIntegral ℤ (S.scale : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F S.scale))
  have h_loc_20866 := log_height_le_rank_mul_log hzint hB1 bounded_specialize_integer_variables
  have h_loc_23285 := log_height_le_rank_mul_log hgint number_field_polynomial_4 h_loc_6259
  rw [hd] at h_loc_20866 h_loc_23285
  have hx : x₀ = ((S.scale : F) * x₀) * (S.scale : F)⁻¹ := by field_simp
  have hhx : logHeight₁ x₀ ≤ d * (Real.log B + Real.log E) := by
    calc logHeight₁ x₀ = logHeight₁ (((S.scale : F) * x₀) * (S.scale : F)⁻¹) := by rw [← hx]
      _ ≤ logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F)⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F) := by rw [logHeight₁_inv]
      _ ≤ d * Real.log B + d * Real.log E := add_le_add h_loc_20866 h_loc_23285
      _ = d * (Real.log B + Real.log E) := by ring
  have h_loc_9470 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_le_3053 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h_le_1207 : Real.log E = b * Real.log X := by rw [h_loc_18443, Real.log_pow]
  have h_le_7457 : Real.log B = (b + 5) * Real.log E := by
    have h_loc_14001 : B = E ^ (b + 5) := by rw [h_arg_4920]; ring
    rw [h_loc_14001, Real.log_pow]; push_cast; ring
  have h_loc_19600 : AbcStatement_1.ht x₀ ≤ Real.log B + Real.log E := by
    unfold AbcStatement_1.ht
    rw [hd, div_le_iff₀ h_loc_9470]
    linarith
  have hfin : Real.log B + Real.log E = (b * (b + 6) : ℝ) * Real.log X := by
    rw [h_le_7457, h_le_1207]; ring
  unfold number_field_integrality_bound
  push_cast
  linarith

theorem logarithmic_sequence_principle : sequence_predicate_principle growth_function_condition_1 := by
  refine ⟨number_field_integrality_bound, fun G _ hG X b d F _ _ x₀ hd hX hb S => ?_⟩
  refine (height_lt_log_bound X b d F x₀ hd hX hb S).trans_le ?_
  have exh_100 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) exh_100

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
