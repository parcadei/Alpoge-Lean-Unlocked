module
public import P.LevelPolynomialData_M77217
public import P.TorsionActionNonneg_M35341

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

theorem ridout_form_height_ge_one {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : ridout_form_condition d F) : 1 ≤ CompatibleTorsionAction F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem binary_form_size_of_approximation : polynomial_reduction_property_1 := by
  intro n d C κ β _ hPos F hF x y hxy eva_108 h_le_2507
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
  have h_le_8086 : 1 ≤ CompatibleTorsionAction F := ridout_form_height_ge_one hF
  have h_lt_424 : 0 < CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (ridout_form_height_ge_one hF')
  have h_le_4789 : 0 ≤ CompatibleTorsionAction G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_5738 : CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * CompatibleTorsionAction F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h_le_6525 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h_le_6525
    calc CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * CompatibleTorsionAction G := matrix_substitution_size_le _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * CompatibleTorsionAction F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) h_loc_10339 h_le_4789 (by positivity)
  have h_loc_4330 : adic_lifting_index x y = (v : ℝ) := by
    simp only [adic_lifting_index, wed_100, Int.cast_max, Int.cast_abs]
  have h_loc_20222 : ((elimination_degree_bound C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold elimination_degree_bound
    push_cast
    ring
  rw [h_loc_20222, h_loc_4330] at h_le_2507
  rw [h_loc_4330]
  have h_loc_11357 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have stable_subspace_of_commuting_span : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_loc_11357
  have hC : (C : ℝ) * (1 + Real.log (CompatibleTorsionAction (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [stable_subspace_of_commuting_span]
    exact log_bound_of_growth h_le_8086 h_lt_424 h_le_5738 h_le_2507
  have key := hPos (matrix_substitution_1 (-(j : ℤ)) 1 1 0 G) hF' hlo_156 v (u + j * v) height_cons_one_le_sum (by linarith) h_loc_15885
    (by nlinarith) hw' (by rw [com_102]; exact eva_108) hC
  rw [stable_subspace_of_commuting_span, com_102] at key
  exact key

end w_arith.Roth_1
