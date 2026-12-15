module
public import P.NonzeroCoeffVanishingCriterion_M13269
public import P.ResidueCongrMul_M48751

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

namespace total_degree_bound

theorem card_support_le_of_homogeneous {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases wed_100 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) wed_100
      · simp [Finsupp.notMem_support_iff.mp wed_100]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ card ι := by simp

theorem coefficient_height_le_card_mul_exp {ι : Type} [Fintype ι] {D : ℕ} {t : ℝ} (P : MvPolynomial ι ℤ)
    (hD : P.totalDegree ≤ D) (ht : ∀ e, w_arith.derivation_finset_prod (P.coeff e) ≤ t) :
    (coefficient_height P : ℝ) ≤ (((D + 1) ^ card ι : ℕ) : ℝ) * Real.exp t := by
  have hc : ∀ e, (((P.coeff e).natAbs : ℕ) : ℝ) ≤ Real.exp t := by
    intro e
    have h1 : (((P.coeff e).natAbs : ℕ) : ℝ) ≤ max 1 |((P.coeff e : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_right _ _
    refine h1.trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.2 (ht e)
  unfold coefficient_height
  rw [Nat.cast_sum]
  calc (∑ e ∈ P.support, (((P.coeff e).natAbs : ℕ) : ℝ)) ≤ ∑ _e ∈ P.support, Real.exp t :=
        Finset.sum_le_sum fun e _ => hc e
    _ = (P.support.card : ℝ) * Real.exp t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast card_support_le_of_homogeneous P hD

theorem log_size_le_of_nat_abs_le {c : ℤ} {Y S : ℕ} (hY : 1 ≤ Y) (hc : c.natAbs ≤ Y ^ S) :
    w_arith.derivation_finset_prod c ≤ S * Real.log Y := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le
  · exact one_le_pow₀ (by exact_mod_cast hY)
  · have h : (((c.natAbs : ℕ) : ℝ)) ≤ ((Y ^ S : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    push_cast at h
    exact h

theorem log_size_succ_le_pow (n : ℕ) : Real.log ((size n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
  have h0 : size n + 1 ≤ 2 ^ (2 ^ n + 1) := by
    unfold size; rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ n); omega
  have h1 : (size n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ n + 1) := by exact_mod_cast h0
  have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  calc Real.log ((size n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 ^ n + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = ((2 ^ n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 ^ (n + 1) := by rw [mul_one]; exact_mod_cast h2

theorem derivation_bound_le_div {c : ℤ} {Q : ℕ} {J : ℝ} (hQ : 0 < Q) (h : (Q : ℝ) * w_arith.derivation_finset_prod c ≤ J) :
    w_arith.derivation_finset_prod c ≤ J / Q := by
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  linarith

theorem symplectic_block_size_estimate {m S X N a n k : ℕ} {J : ℝ} {c : ℤ} (hX : 2 ≤ X) (hS : (0 : ℝ) < S)
    (hk : k ≤ a) (hc : c.natAbs ≤ max X N ^ S)
    (hN : (N : ℝ) ≤ (((size n + 1) ^ k : ℕ) : ℝ) * Real.exp (J / ((2 * (m + 1) * S : ℕ) : ℝ)))
    (blo_104 : ((m * S : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2) :
    (m : ℝ) * w_arith.derivation_finset_prod c ≤ J := by
  push_cast at hN blo_104
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have h_le_3053 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_loc_16021 : 0 ≤ J := by
    have : 0 ≤ (m : ℝ) * S * (Real.log X + a * 2 ^ (n + 1)) := by positivity
    linarith
  set t : ℝ := J / (2 * (m + 1) * S) with ht
  have exc_101 : 0 ≤ t := by positivity
  set B : ℝ := ((size n : ℝ) + 1) ^ k * Real.exp t with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ size n)])) (Real.one_le_exp exc_101)
  have h_le_8419 : ((max X N : ℕ) : ℝ) ≤ X * B := by
    rw [Nat.cast_max]
    apply max_le <;> nlinarith
  have h_loc_19385 : Real.log (max X N : ℕ) ≤ Real.log X + a * 2 ^ (n + 1) + t := by
    have h_lt_565 : (0 : ℝ) < X := by linarith
    have h3 : 0 ≤ Real.log ((size n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ size n)])
    have h1 := log_size_succ_le_pow n
    have h2 : (k : ℝ) ≤ a := by exact_mod_cast hk
    calc Real.log (max X N : ℕ) ≤ Real.log (X * B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < max X N)) h_le_8419
      _ = Real.log X + k * Real.log ((size n : ℝ) + 1) + t := by
          rw [hB, Real.log_mul h_lt_565.ne' (by positivity), Real.log_mul (by positivity)
            (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring
      _ ≤ Real.log X + a * 2 ^ (n + 1) + t := by
          have : (k : ℝ) * Real.log ((size n : ℝ) + 1) ≤ a * 2 ^ (n + 1) :=
            mul_le_mul h2 h1 h3 (by positivity)
          linarith
  have mul_map_div_of_fixed := log_size_le_of_nat_abs_le (by omega : 1 ≤ max X N) hc
  have h_loc_5883 : (m : ℝ) * S * t ≤ J / 2 := by
    rw [ht, show (m : ℝ) * S * (J / (2 * (m + 1) * S)) = m * J / (2 * (m + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * w_arith.derivation_finset_prod c ≤ m * (S * Real.log (max X N : ℕ)) :=
        mul_le_mul_of_nonneg_left mul_map_div_of_fixed hm0
    _ ≤ m * (S * (Real.log X + a * 2 ^ (n + 1) + t)) := by gcongr
    _ = m * S * (Real.log X + a * 2 ^ (n + 1)) + m * S * t := by ring
    _ ≤ J / 2 + J / 2 := add_le_add blo_104 h_loc_5883
    _ = J := by ring

end total_degree_bound

open total_degree_bound in
theorem total_degree_estimate : total_degree_bound := by
  intro hR h_loc_6968 𝒢 a X L n L' m J β _ y H hs hβ h_ne_zero_72 h_le_4045 hn hX hy hind hH h_loc_11949 com_102 blo_104
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = size (n + submodule_dimension_bound_of_span a 1) := ⟨_, rfl⟩
  rw [← hS] at h_loc_11949 blo_104
  set X' := max X (coefficient_height H) with hX'
  have h_le_1231 : 2 ≤ X' := le_max_of_le_left hX
  have h_loc_18716 : projective_point_field_condition X' (size n) H :=
    ⟨h_loc_11949.1, (le_max_right _ _).trans (Nat.le_self_pow (size_pos_1 n).ne' _)⟩
  have h_loc_7254 : ∀ b, 𝒢.EquivariantDomainMap X' n (y b) := fun b =>
    𝒢.equivariant_domain_map_mono_1 (by omega) (le_max_left _ _) h_le_4045 (hy b)
  have hg : 𝒢.EquivariantDomainMap X' (n + submodule_dimension_bound_of_span a 1) (aeval y H) :=
    (hR ℚ 𝒢 a X' n).2.2.2.1 β y H hs (h_ne_zero_72.trans h_le_4045) h_le_1231 (le_two_pow_of_le hβ) h_loc_7254 h_loc_18716
  have hg0 : aeval y H ≠ 0 := by
    intro h0
    have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply hind
      rw [map_zero, MvPolynomial.aeval_map_algebraMap]
      exact h0
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [is_unit_of_matrix_base_change, map_zero]))
  obtain ⟨hgA, h_loc_6259⟩ := place_aeval 𝒢.z y (fun b => (hy b).1) H
  obtain ⟨p, hp0, hpdeg, hpc, h_loc_17970⟩ :=
    h_loc_6968 ℚ 𝒢 X' (n + submodule_dimension_bound_of_span a 1) (aeval y H) hgA hg0 (h_loc_6259.trans com_102) hg.2
  rw [← hS] at hpdeg hpc
  refine ⟨p, hp0, ⟨hpdeg.trans (by rw [hS]; exact polynomial_size_bounds_mono_2 hn), fun e => ?_⟩, h_loc_17970⟩
  have h_lt_1189 : (0 : ℝ) < S := by rw [hS]; exact_mod_cast size_pos_1 _
  have hQ : 0 < 2 * (m + 1) * S := by rw [hS]; exact Nat.mul_pos (by omega) (size_pos_1 _)
  exact symplectic_block_size_estimate hX h_lt_1189 hβ (hpc e)
    (coefficient_height_le_card_mul_exp H h_loc_11949.1 fun e' => derivation_bound_le_div hQ (h_loc_11949.2 e')) blo_104

end w_arith.V.number_field_polynomial_2
