import P.TorsionActionNonneg_M69746
import P.BinarySupportSumEqDegree_M38082

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

private theorem ridout_form_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : ridout_form_condition d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem torsion_action_nonneg (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ CompatibleTorsionAction Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem one_le_form_size {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ CompatibleTorsionAction Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem exists_sign_mul_abs (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem exists_normalized_form {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : ridout_form_condition d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), ridout_form_condition d G ∧ CompatibleTorsionAction G ≤ CompatibleTorsionAction F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ exists_partial_specialization_lift G u v = exists_partial_specialization_lift F x y := by
  obtain ⟨s, hs, hsx⟩ := exists_sign_mul_abs x
  obtain ⟨r, hr, h_loc_23522⟩ := exists_sign_mul_abs y
  have dif_105 : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨matrix_substitution_1 s 0 0 r F, |x|, |y|, ridout_form_matrix_substitution ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * h_loc_23522⟩, ?_⟩
    · rcases dif_105 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using matrix_substitution_size_le s 0 0 r hF.1
    · rw [partial_specialization_matrix_substitution]
      simp only [zero_mul, add_zero, zero_add, hsx, h_loc_23522]
  · refine ⟨matrix_substitution_1 0 s r 0 F, |y|, |x|, ridout_form_matrix_substitution ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * h_loc_23522⟩, ?_⟩
    · rcases dif_105 with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using matrix_substitution_size_le 0 s r 0 hF.1
    · rw [partial_specialization_matrix_substitution]
      simp only [zero_mul, add_zero, zero_add, hsx, h_loc_23522]

theorem log_bound_of_growth {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have exh_100 : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      has_matrix_derivative_at_ratio
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have h_loc_24386 : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX analytic_geometry
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem polynomial_complexity_condition_holds_1 : degree_growth_polynomial_complexity_condition := by
  intro d C κ _ hPos F hF
  unfold binary_polynomial_growth
  intro x y hxy eva_108 h_le_2507
  obtain ⟨G, u, v, hG, h_loc_10339, hu, huv, wed_100, hcop, exi_115⟩ := exists_normalized_form hF hxy
  obtain ⟨j, hj1, h_loc_2026, hj⟩ := exists_negative_specialization_ne_zero hG
  have hF' : ridout_form_condition d (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) := ridout_form_matrix_substitution (Or.inr (by ring)) hG
  have hlo_156 : exists_partial_specialization_lift (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [partial_specialization_matrix_substitution]
    simpa using hj
  have hxv : |x| ≤ v := wed_100 ▸ le_max_left _ _
  have hyv : |y| ≤ v := wed_100 ▸ le_max_right _ _
  have height_cons_one_le_sum : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have h_lt_759 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have h_loc_24216 : (j : ℤ) ≤ d + 1 := by exact_mod_cast h_loc_2026
  have has_matrix_derivative_at_ratio : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have h_loc_15885 : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have com_102 : exists_partial_specialization_lift (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = exists_partial_specialization_lift F x y := by
    rw [partial_specialization_matrix_substitution, ← exi_115]
    congr 1 <;> ring
  have h_le_8086 : 1 ≤ CompatibleTorsionAction F := one_le_form_size (ridout_form_ne_zero hF)
  have h_lt_424 : 0 < CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (one_le_form_size (ridout_form_ne_zero hF'))
  have h_le_5738 : CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * CompatibleTorsionAction F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h_le_6525 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h_le_6525
    calc CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * CompatibleTorsionAction G := matrix_substitution_size_le _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * CompatibleTorsionAction F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) h_loc_10339 (torsion_action_nonneg G) (by positivity)
  have h_loc_4330 : adic_lifting_index x y = (v : ℝ) := by
    simp only [adic_lifting_index, wed_100, Int.cast_max, Int.cast_abs]
  have h_loc_20222 : ((elimination_degree_bound C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold elimination_degree_bound
    push_cast
    ring
  rw [h_loc_20222, h_loc_4330] at h_le_2507
  have h_loc_11357 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have stable_subspace_of_commuting_span : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_loc_11357
  have hC : (C : ℝ) * (1 + Real.log (CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [stable_subspace_of_commuting_span]
    exact log_bound_of_growth h_le_8086 h_lt_424 h_le_5738 h_le_2507
  have hpos := hPos (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) hF' hlo_156
  unfold binary_form_bound at hpos
  have key := hpos v (u + j * v) height_cons_one_le_sum (by linarith) h_loc_15885 (by nlinarith) hw' (by rw [com_102]; exact
      eva_108)
    hC
  simp only [stable_subspace_of_commuting_span, com_102] at key
  rw [sub_zero, h_loc_4330]
  exact key

end ExplicitBounds_1.PolynomialGrowthBounds
