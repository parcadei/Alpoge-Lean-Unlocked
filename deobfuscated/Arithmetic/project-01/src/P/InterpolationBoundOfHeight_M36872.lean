import Mathlib
import P.PeriodCurveEqMarkedCurve_M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial

noncomputable section

theorem period_integer_relation_trivial (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ)
    (by simpa [Complex.real_smul] using h)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem period_pair_fst_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  intro h
  have := period_integer_relation_trivial L 1 0 (by simp [h])
  exact one_ne_zero this.1

theorem second_period_ne_zero_3 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  intro h
  have := period_integer_relation_trivial L 0 1 (by simp [h])
  exact one_ne_zero this.2

theorem det_mul_first_period (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    ((M.det : ℤ) : ℂ) * L'.ω₁ = (M 1 1 : ℂ) * L.ω₁ - (M 0 1 : ℂ) * L.ω₂ ∧
      ((M.det : ℤ) : ℂ) * L'.ω₂ = -(M 1 0 : ℂ) * L.ω₁ + (M 0 0 : ℂ) * L.ω₂ := by
  rw [Matrix.det_fin_two]
  push_cast
  constructor
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring

theorem interpolation_bound_of_height (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) : M.det ≠ 0 := by
  intro hd
  obtain ⟨a1, a2⟩ := det_mul_first_period L L' M h0 h1
  rw [hd] at a1 a2
  push_cast at a1 a2
  obtain ⟨h_loc_8636, h_loc_17818⟩ := period_integer_relation_trivial L (M 1 1) (-(M 0 1)) (by push_cast; linear_combination -a1)
  obtain ⟨frame_sub_ne_zero, symplectic_entry_eq_dot_product⟩ := period_integer_relation_trivial L (-(M 1 0)) (M 0 0) (by push_cast; linear_combination -a2)
  have : L.ω₁ = 0 := by
    have ha : M 0 0 = 0 := symplectic_entry_eq_dot_product
    have hb : M 0 1 = 0 := by omega
    rw [h0, ha, hb]; simp
  exact period_pair_fst_ne_zero L this

theorem period_lattice_matrix_relation (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) (k : ℤ) (hk : k ≠ 0)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : ∀ i j, M i j = k * N i j) :
    ∀ w ∈ L'.lattice, ((k * N.det : ℤ) : ℂ) * w ∈ L.lattice := by
  obtain ⟨a1, a2⟩ := det_mul_first_period L L' M h0 h1
  have dif_105 : M.det = k ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [dif_105] at a1 a2
  simp only [hN] at a1 a2
  push_cast at a1 a2
  have evr_100 : ((k * N.det : ℤ) : ℂ) * L'.ω₁ = (N 1 1 : ℂ) * L.ω₁ - (N 0 1 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a1
  have blm_100 : ((k * N.det : ℤ) : ℂ) * L'.ω₂ = -(N 1 0 : ℂ) * L.ω₁ + (N 0 0 : ℂ) * L.ω₂ := by
    apply mul_left_cancel₀ hk'; push_cast; linear_combination a2
  generalize ((k * N.det : ℤ) : ℂ) = c at evr_100 blm_100 ⊢
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  rw [PeriodPair.mem_lattice]
  refine ⟨m * N 1 1 - n * N 1 0, -(m * N 0 1) + n * N 0 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * evr_100 - (n : ℂ) * blm_100

theorem period_relation_of_lattice_multiples (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂)
    (hw : ∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) :
    ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1 := by
  intro k hk
  have hd := interpolation_bound_of_height L L' M h0 h1
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j, M i j = (k : ℤ) * N i j :=
    ⟨fun i j => (hk i j).choose, fun i j => (hk i j).choose_spec⟩
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    apply hd
    have : M = 0 := by ext i j; simp [hN i j]
    simp [this]
  obtain ⟨w, h_le_1649, stable_subspace_of_commuting_span⟩ := hw
  have dif_105 : M.det = (k : ℤ) ^ 2 * N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hN 0 0, hN 0 1, hN 1 0, hN 1 1]; ring
  have lie_103 : N.det ≠ 0 := by rintro h; rw [h] at dif_105; simp at dif_105; exact hd dif_105
  have hmem := period_lattice_matrix_relation L L' M h0 h1 k (by exact_mod_cast matrix_comparison_of_local_data) N hN w h_le_1649
  set m : ℕ := ((k : ℤ) * N.det).natAbs with hm
  have hm0 : 0 < m := by
    rw [hm]; exact Int.natAbs_pos.mpr (mul_ne_zero (by exact_mod_cast matrix_comparison_of_local_data) lie_103)
  have h_loc_20187 : (m : ℂ) * w ∈ L.lattice := by
    rcases Int.natAbs_eq ((k : ℤ) * N.det) with h | h
    · have : ((m : ℤ) : ℂ) = (((k : ℤ) * N.det : ℤ) : ℂ) := by rw [hm, ← h]
      rw [← Int.cast_natCast, this]; exact hmem
    · have : ((m : ℤ) : ℂ) = -(((k : ℤ) * N.det : ℤ) : ℂ) := by
        rw [hm]; nth_rewrite 2 [h]; push_cast; ring
      rw [← Int.cast_natCast, this, neg_mul]; exact L.lattice.neg_mem hmem
  have hle := stable_subspace_of_commuting_span m hm0 h_loc_20187
  rw [dif_105, hm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at hle
  simp only [Int.natAbs_natCast] at hle
  have hN1 : 1 ≤ N.det.natAbs := Int.natAbs_pos.mpr lie_103
  have : k ^ 2 * N.det.natAbs ≤ k * N.det.natAbs := hle
  have val_151 : k ≤ 1 := by
    by_contra hc
    push Not at hc
    have : k * N.det.natAbs < k ^ 2 * N.det.natAbs := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      nlinarith
    omega
  omega

theorem is_integral_of_preserves_lattice (L : PeriodPair) (β : ℂ) (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : IsIntegral ℤ β := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h _ L.ω₂_mem_lattice)
  have key : ((β - a) * (β - e) - b * c) * L.ω₁ = 0 := by
    linear_combination (-(β - (e : ℂ))) * hab - (b : ℂ) * hce
  have hq : (β - a) * (β - e) - b * c = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h (period_pair_fst_ne_zero L)
  refine ⟨X ^ 2 - C (a + e) * X + C (a * e - b * c), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    push_cast
    linear_combination hq

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_polynomial_condition_holds : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_matrix_primitive_of_order_bound := by
  intro L L' M h0 h1 hw
  exact WeierstrassPolynomials_2.period_relation_of_lattice_multiples L L' M h0 h1 hw

theorem weierstrass_integral_condition_2 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_period_condition_2 := by
  intro L β h
  exact WeierstrassPolynomials_2.is_integral_of_preserves_lattice L β h

end residue_matrix_condition_6.WeierstrassPolynomials_1

