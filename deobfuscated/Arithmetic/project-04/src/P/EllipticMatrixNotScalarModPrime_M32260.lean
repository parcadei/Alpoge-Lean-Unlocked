module

public import P.PrescribedLocalFactors_M00031
public import P.ScalarCongruenceIffDvdDet_M68433
public import P.CommutantEqSpan_M13680
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped UpperHalfPlane

namespace finite_measure_condition_2

private theorem elliptic_matrix_not_scalar_mod_prime {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hdisc : A.trace ^ 2 < 4 * l) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro h
  have e : ∀ i j, ((A i j : ℤ) : ZMod p) = (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) i j :=
    fun i j => by rw [← h, Matrix.map_apply]
  have symplectic_entry_eq_dot_product := e 0 0
  have h_loc_17818 := e 0 1
  have frame_sub_ne_zero := e 1 0
  have h_loc_8636 := e 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero h_loc_8636
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h_loc_17818
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp frame_sub_ne_zero
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).mp
    (by push_cast; rw [symplectic_entry_eq_dot_product, h_loc_8636, sub_self])
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two] at hdisc
  have hlo_102 : 4 * (l : ℤ) - (A 0 0 + A 1 1) ^ 2 = (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by
    rw [← hA]
    linear_combination (-(A 0 0 - A 1 1) - p * w) * hw - 4 * A 1 0 * hu - 4 * p * u * hu'
  have hl' : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hl
  have hpos : 0 < (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by rw [← hlo_102]; linarith
  have hp2 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  have hm : 1 ≤ -(w ^ 2) - 4 * u * u' := by
    have := pos_of_mul_pos_right hpos hp2.le
    omega
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

theorem period_matrix_intertwining {p : ℕ} (hp : p.Prime) {l : ℕ}
    (mul_map_div_of_fixed : 16 * l ^ 2 < 3 * p) {A₁ A₂ Y : Matrix (Fin 2) (Fin 2) ℤ} (hA₁ : A₁.det = l)
    (hdisc : A₁.trace ^ 2 < 4 * l) {τ₁ τ₂ : ℍ} (hτ : PrescribedLocalFactors A₁ τ₁ τ₁) (hY : PrescribedLocalFactors Y τ₁ τ₂)
    (h_loc_6356 : 3 * Y.det ≤ 4 * l)
    (h_mem_956 : Y * A₁ = A₂ * Y) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_loc_23242 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors X₀ τ₁ τ₂ ∧
      (∃ c : ZMod p, c ≠ 0 ∧ X₀.map ((↑) : ℤ → ZMod p) = c • ψ) ∧
      3 * X₀.det ≤ 16 * l ^ 2 * p := by
  classical
  have := Fact.mk hp
  have hl : (1 : ℤ) ≤ l := by
    have : (0 : ℤ) < 4 * l := lt_of_le_of_lt (sq_nonneg _) hdisc
    omega
  have h_loc_24916 : (16 * (l : ℤ) ^ 2) < 3 * p := by exact_mod_cast mul_map_div_of_fixed
  have h_lt_1171 : 0 < Y.det := hY.1
  have h_lt_234 : Y.det < p := by nlinarith
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map ((↑) : ℤ → ZMod p) = M.map (↑) * N.map (↑) := fun M N => by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod p))
  have dif_105 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.map ((↑) : ℤ → ZMod p)).det = ((M.det : ℤ) : ZMod p) := fun M => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have h_lt_43 : 4 * l < p ^ 2 := by
    have h1 : 1 ≤ l := by exact_mod_cast hl
    have abv_100 : 6 ≤ p := by nlinarith
    nlinarith
  have hs : ∀ s : ZMod p, A₁.map ((↑) : ℤ → ZMod p) ≠ s • 1 :=
    elliptic_matrix_not_scalar_mod_prime hp h_lt_43 hA₁ hdisc
  set rank_bound := Y.map ((↑) : ℤ → ZMod p) with h_le_854
  set prime_power_differential_independence_condition := A₁.map ((↑) : ℤ → ZMod p) with h_arg_10675
  set differential_linear_condition := A₂.map ((↑) : ℤ → ZMod p) with h_le_4276
  have h_loc_13206 : IsUnit rank_bound.det := by
    rw [isUnit_iff_ne_zero, h_le_854, dif_105]
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have := Int.le_of_dvd h_lt_1171 hd
    omega
  have h_loc_8738 : rank_bound * prime_power_differential_independence_condition = differential_linear_condition * rank_bound := by rw [h_le_854, h_arg_10675, h_le_4276, ← hmul, ← hmul, h_mem_956]
  obtain ⟨N, hN⟩ : ∃ N, N = rank_bound⁻¹ * ψ := ⟨_, rfl⟩
  have h_loc_5409 : rank_bound * N = ψ := by
    rw [hN, ← mul_assoc, Matrix.mul_nonsing_inv _ h_loc_13206, one_mul]
  have hcomm : Commute N prime_power_differential_independence_condition := by
    have e : rank_bound * (N * prime_power_differential_independence_condition) = rank_bound * (prime_power_differential_independence_condition * N) := by
      calc rank_bound * (N * prime_power_differential_independence_condition) = (rank_bound * N) * prime_power_differential_independence_condition := (mul_assoc _ _ _).symm
        _ = differential_linear_condition * (rank_bound * N) := by rw [h_loc_5409, h_loc_23242]
        _ = (differential_linear_condition * rank_bound) * N := (mul_assoc _ _ _).symm
        _ = (rank_bound * prime_power_differential_independence_condition) * N := by rw [h_loc_8738]
        _ = rank_bound * (prime_power_differential_independence_condition * N) := mul_assoc _ _ _
    have e' := congrArg (rank_bound⁻¹ * ·) e
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ h_loc_13206, one_mul] at e'
    exact e'
  obtain ⟨a₀, b₀, hab⟩ := Matrix.commutant_eq_span hs hcomm
  have eva_108 : ¬(a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h0, h1⟩
    apply hψ
    rw [← h_loc_5409, hab, h0, h1]
    simp
  set v : Fin 2 → ℤ := ![(a₀.val : ℤ), (b₀.val : ℤ)] with h_arg_13349
  have hcast : ∀ c : ZMod p, (((c.val : ℤ)) : ZMod p) = c := fun c => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have wed_100 : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1) := by
    rintro ⟨h0, h1⟩
    apply eva_108
    have e0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    simp only [h_arg_13349, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] at e0 e1
    exact ⟨e0, e1⟩
  set s := Nat.sqrt p with h_arg_4937
  have commuting_matrix_polynomial_relation : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have det_eq_weight_two_minor : s * s ≤ p := Nat.sqrt_le p
  have hslt : s < p := Nat.sqrt_lt_self hp.one_lt
  have h_loc_18314 := Int.box_card_le_prime_mul_congruence_count hp v (fun _ => s)
  obtain ⟨x, hx⟩ : (Finset.filter (fun x : Fin 2 → ℤ => x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0)
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(s : ℤ)) s)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    simp only [h0, zero_add, mul_one] at h_loc_18314
    omega
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨height_bound_scaled_monomial, hx0, hxv⟩ := hx
  obtain ⟨k, hk⟩ := (Int.scalar_congruence_iff_dvd_det hp wed_100 x).mpr hxv
  have h_loc_22265 : ∀ i, (x i : ZMod p) = (k : ZMod p) * ((v i : ℤ) : ZMod p) := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hk i)
    push_cast at this
    exact sub_eq_zero.mp this
  have matrix_comparison_of_local_data : (x 0 : ZMod p) = (k : ZMod p) * a₀ := by
    rw [h_loc_22265 0]; simp [h_arg_13349]
  have val_151 : (x 1 : ZMod p) = (k : ZMod p) * b₀ := by
    rw [h_loc_22265 1]; simp [h_arg_13349]
  have habs : ∀ i, |x i| ≤ s := fun i => abs_le.mpr (Finset.mem_Icc.mp (height_bound_scaled_monomial i))
  have h_ne_210 : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hx0
    ext i
    have hi : (x i : ZMod p) = 0 := by rw [h_loc_22265 i, h0, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt (habs i) (by exact_mod_cast hslt))
  set a := x 0 with h_arg_1638
  set b := x 1 with h_arg_11181
  have hsq : ∀ i, x i ^ 2 ≤ p := fun i => by
    have h1 := abs_le.mp (habs i)
    have h2 : ((s * s : ℕ) : ℤ) ≤ p := by exact_mod_cast det_eq_weight_two_minor
    push_cast at h2
    nlinarith [h1.1, h1.2]
  have polynomial_differentiation : a ^ 2 ≤ p := hsq 0
  have hb2 : b ^ 2 ≤ p := hsq 1
  have h_loc_2765 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  set M : Matrix (Fin 2) (Fin 2) ℤ := a • 1 + b • A₁ with hM
  set t := A₁.trace with ht
  have h_le_2281 : ∀ i j, M i j = (if i = j then a else 0) + b * A₁ i j := fun i j => by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> ring
  have h_loc_13052 : M 0 0 = a + b * A₁ 0 0 := by rw [h_le_2281]; simp
  have h_loc_7801 : M 0 1 = b * A₁ 0 1 := by rw [h_le_2281]; simp
  have h_le_6607 : M 1 0 = b * A₁ 1 0 := by rw [h_le_2281]; simp
  have h_loc_24179 : M 1 1 = a + b * A₁ 1 1 := by rw [h_le_2281]; simp
  have h_loc_14830 : M.det = a ^ 2 + a * b * t + b ^ 2 * l := by
    rw [← hA₁, ht, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, h_loc_13052, h_loc_7801,
      h_le_6607, h_loc_24179]
    ring
  have local_valuation_transfer_of_variable_family : 4 * (a ^ 2 + a * b * t + b ^ 2 * l) =
      (2 * a + b * t) ^ 2 + b ^ 2 * (4 * l - t ^ 2) := by
    ring
  have h_lt_421 : 0 < M.det := by
    rw [h_loc_14830]
    by_cases analytic_polynomial_condition_of_special_linear : b = 0
    · have ha0 : a ≠ 0 := h_loc_2765.resolve_right (not_not.mpr analytic_polynomial_condition_of_special_linear)
      rw [analytic_polynomial_condition_of_special_linear]
      have : 0 < a ^ 2 := by positivity
      linarith
    · have h1 : 0 < b ^ 2 * (4 * l - t ^ 2) := mul_pos (by positivity) (sub_pos.mpr hdisc)
      have h2 : 0 ≤ (2 * a + b * t) ^ 2 := sq_nonneg _
      linarith
  have h_mem_608 : M.det ≤ 4 * l * p := by
    rw [h_loc_14830]
    have h0 : 4 * (a * b * t) ≤ 4 * a ^ 2 + b ^ 2 * t ^ 2 := by
      have e : (2 * a - b * t) ^ 2 = 4 * a ^ 2 - 4 * (a * b * t) + b ^ 2 * t ^ 2 := by ring
      linarith [sq_nonneg (2 * a - b * t)]
    have h1 : b ^ 2 * t ^ 2 ≤ b ^ 2 * (4 * l) := mul_le_mul_of_nonneg_left hdisc.le (sq_nonneg b)
    have h2 : b ^ 2 * (l : ℤ) ≤ p * l := mul_le_mul_of_nonneg_right hb2 (by positivity)
    have h3 : (p : ℤ) ≤ p * l := le_mul_of_one_le_right (by positivity) hl
    linarith
  refine ⟨Y * M, ⟨?_, ?_⟩, ⟨(k : ZMod p), h_ne_210, ?_⟩, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos h_lt_1171 h_lt_421
  · obtain ⟨-, h_le_5311⟩ := hY
    obtain ⟨-, hτ2⟩ := hτ
    have hX : ∀ i j, (Y * M) i j = Y i 0 * M 0 j + Y i 1 * M 1 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hX, hX, hX, hX, h_loc_13052, h_loc_7801, h_le_6607, h_loc_24179]
    push_cast
    linear_combination ((b : ℂ) * A₁ 1 0 * τ₁ + (a + b * A₁ 1 1)) * h_le_5311 +
      (b : ℂ) * (Y 0 0 - Y 1 0 * τ₂) * hτ2
  · have hMb : M.map ((↑) : ℤ → ZMod p) = (k : ZMod p) • N := by
      rw [hab]
      ext i j
      rw [Matrix.map_apply, h_le_2281, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, h_arg_10675, Matrix.map_apply]
      push_cast
      rw [matrix_comparison_of_local_data, val_151]
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    rw [hmul, hMb, Matrix.mul_smul, h_loc_5409]
  · rw [Matrix.det_mul]
    calc 3 * (Y.det * M.det) = 3 * Y.det * M.det := by ring
      _ ≤ 4 * l * M.det := mul_le_mul_of_nonneg_right h_loc_6356 h_lt_421.le
      _ ≤ 4 * l * (4 * l * p) := mul_le_mul_of_nonneg_left h_mem_608 (by positivity)
      _ = 16 * l ^ 2 * p := by ring

end finite_measure_condition_2
