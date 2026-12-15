module
public import P.TsumFinCons_M26651
public import P.ThetaValueEqZeroShift_M24649
public import P.ExistsSurjectiveResidueMap_M44222
public import P.ThetaPartialDerivative_M40513
public import P.TorusApproximationOfLinearMaps_M92482

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def rank_condition_perm (M : ℕ) [NeZero M] : Equiv.Perm (Der_100 (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma fin_neg_mod_eq {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma fin_eq_of_int_mod_eq {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma fin_two_neg_eq_self (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma half_mod_remainder_of_congruence {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have h_loc_2751 : 4 * m / 4 = m := by omega
  rw [h2, h_loc_2751] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma parity_eq_of_neg_mod_eq_even {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem theta_characteristic_transform_condition {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : Der_100 (g + 1) M}
    {s : Der_100 (g + 1) 2} (h : characteristic_compatibility c s) : characteristic_compatibility (rank_condition_perm M c) (rank_condition_perm 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [rank_condition_perm, Equiv.coe_fn_mk, Function.update_self, fin_two_neg_eq_self]
      exact half_mod_remainder_of_congruence (NeZero.pos M) h4 (s.2 0).isLt (fin_neg_mod_eq _) (h 0).2
    · simpa [rank_condition_perm] using (h 0).1
  · simpa [rank_condition_perm, Function.update_of_ne hj] using h j

theorem transformed_characteristics_compatible {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : Der_100 (g + 1) M}
    (h : rank_data_compatible c c') : rank_data_compatible (rank_condition_perm M c) (rank_condition_perm M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [rank_condition_perm, Equiv.coe_fn_mk, Function.update_self]
      rw [parity_eq_of_neg_mod_eq_even h2 (fin_neg_mod_eq _), parity_eq_of_neg_mod_eq_even h2 (fin_neg_mod_eq _)]
      exact (h 0).2
    · simpa [rank_condition_perm] using (h 0).1
  · simpa [rank_condition_perm, Function.update_of_ne hj] using h j

private lemma exponential_phase_identity_1 (M a b k : ℕ) [NeZero M] :
    residue_character_component M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [residue_character_component, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma theta_vector_transform_smul (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    period_coordinate_transform_1 τ (t • v) = t • period_coordinate_transform_1 τ v := by
  funext i
  simp only [period_coordinate_transform_1, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def derivation_rank_vector {M : ℕ} (c : Der_100 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def integral_characteristic {M : ℕ} (c : Der_100 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma shifted_theta_eq_period_value {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) (c : Der_100 (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    theta_multiderivative_term 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      period_matrix_value τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        theta_multiderivative_term 0 (period_matrix_first_pivot_transform τ) (fun j => (derivation_rank_vector c j : ℝ) / M)
          (fun j => period_coordinate_transform_1 τ ζ j + (integral_characteristic c j : ℂ) / M) := by
  have h := theta_exponential_factorization hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (derivation_rank_vector c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [derivation_rank_vector, neg_div]
    · simp [derivation_rank_vector, Function.update_of_ne hj]
  have spe_100 : (fun j => period_coordinate_transform_1 τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => period_coordinate_transform_1 τ ζ j + (integral_characteristic c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [integral_characteristic]
    · simp [integral_characteristic, Function.update_of_ne hj]
  rw [e1, h, e2, spe_100]

private lemma characteristic_eq_transform_of_congruence {M : ℕ} [NeZero M] (c : Der_100 (g + 1) M)
    (c' : Der_100 (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ derivation_rank_vector c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ integral_characteristic c j [ZMOD M]) :
    c' = rank_condition_perm M c := by
  refine Prod.ext (funext fun j => fin_eq_of_int_mod_eq ?_) (funext fun j => fin_eq_of_int_mod_eq ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [derivation_rank_vector, rank_condition_perm] using (fin_neg_mod_eq (c.2 0)).symm
    · simp [derivation_rank_vector, rank_condition_perm, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [integral_characteristic, rank_condition_perm]
    · simp [integral_characteristic, rank_condition_perm, Function.update_of_ne hj]

private lemma siegel_period_transform {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) :
    Siegel_1 (period_matrix_first_pivot_transform τ) := by
  have h_le_4907 : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← symplectic_factor_eq_period_transform h_le_4907]
  exact siegel_symplectic_action period_transform_matrix_mem_symplectic_group hτ

private lemma quadratic_exponential_derivative_zero (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem theta_transform_and_partial_derivatives {M : ℕ} [NeZero M] :
    ∃ e : Der_100 (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, Siegel_1 τ → ∀ c,
      theta_partial_derivative 0 M τ 0 c =
        residue_character_component M ^ e c * period_matrix_value τ * theta_partial_derivative 0 M (period_matrix_first_pivot_transform τ) 0 (rank_condition_perm M c) ∧
      ∀ j, theta_partial_derivative {j} M τ 0 c = residue_character_component M ^ e c * period_matrix_value τ *
        ∑ k, period_coordinate_transform_1 τ (Pi.single j 1) k * theta_partial_derivative {k} M (period_matrix_first_pivot_transform τ) 0 (rank_condition_perm M c) := by
  have hx := fun c : Der_100 (g + 1) M =>
    theta_congruence_and_derivatives (NeZero.pos M) (derivation_rank_vector c) (integral_characteristic c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = rank_condition_perm M c := fun c => characteristic_eq_transform_of_congruence c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := shifted_theta_eq_period_value hτ c 0
    have wed_100 : period_coordinate_transform_1 τ 0 = 0 := by
      funext i
      simp [period_coordinate_transform_1]
    rw [wed_100, heq c 0 (period_matrix_first_pivot_transform τ) 0, hc'] at h
    rw [theta_partial_derivative, h, exponential_phase_identity_1, theta_partial_derivative]
    simp
    ring
  · have hτ' := siegel_period_transform hτ
    have hf := theta_multiderivative_directional_derivative 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := theta_multiderivative_directional_derivative 0 hτ' (fun i => (derivation_rank_vector c i : ℝ) / M)
      (fun i => (integral_characteristic c i : ℂ) / M) (period_coordinate_transform_1 τ (Pi.single j 1)) 0
    have hh := ((quadratic_exponential_derivative_zero τ (Pi.single j 1)).mul hH).const_mul (period_matrix_value τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have h_loc_24996 : (fun t : ℂ => theta_multiderivative_term 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => period_matrix_value τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            theta_multiderivative_term 0 (period_matrix_first_pivot_transform τ) (fun i => (derivation_rank_vector c i : ℝ) / M)
              ((fun i => (integral_characteristic c i : ℂ) / M) + t • period_coordinate_transform_1 τ (Pi.single j 1))) := by
      funext t
      have h := shifted_theta_eq_period_value hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (integral_characteristic c i : ℂ) / M) + t • period_coordinate_transform_1 τ (Pi.single j 1) =
          fun i => period_coordinate_transform_1 τ (t • Pi.single j 1) i + (integral_characteristic c i : ℂ) / M := by
        funext i
        rw [theta_vector_transform_smul]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [h_loc_24996] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, theta_multiderivative_term {x} (period_matrix_first_pivot_transform τ) (fun i => (derivation_rank_vector c i : ℝ) / M)
        (fun i => (integral_characteristic c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * theta_partial_derivative {x} M (period_matrix_first_pivot_transform τ) 0 (rank_condition_perm M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : theta_partial_derivative {j} M τ 0 c = theta_multiderivative_term {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [theta_partial_derivative]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [exponential_phase_identity_1]
    push_cast
    ring

end w_arith.AbelianHeights_1
