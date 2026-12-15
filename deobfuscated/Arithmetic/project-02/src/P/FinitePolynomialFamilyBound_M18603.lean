module
public import P.ArithmeticBoundsOfPrimeData_M49831

@[expose] public section

noncomputable section
namespace w_arith.V.ArithmeticReduction
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField Module AbcStatement_1 Height
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

theorem finite_polynomial_family_bound_2 : number_field_condition_28 := by
  intro h_loc_2306 h_arg_13254 h_arg_13346 h_arg_3057 γ Φ B _ _ _ s 𝓜 I hs h_arg_197 h_arg_12123 δ hδ C
  obtain ⟨D, c₀, h_loc_1476⟩ := h_loc_2306 γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, h_arg_1178⟩ := h_loc_1476 l
  obtain ⟨e, he⟩ := h_arg_13254 γ Φ B s 𝓜 I h_arg_197 h_arg_12123 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', h_loc_17569, h_arg_14175⟩ := he {κ | κ.BoundedAdjointLattice l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (h_arg_13346 Φ B s l c₀ W (W * d + 1)) (h_arg_1178 (W * d + 1) I h_arg_197) r hr
  have h_ne_zero_1198 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min h_loc_17569 (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v h_le_7493 h_arg_7972 hc theta_pos_1 wed_100 h_loc_19869 hW h_loc_1938 a b h_loc_2605
  have h_loc_8282 : IsUnit (eval_nested_mv_polynomial c t 𝓜.dl) := isUnit_iff_ne_zero.2 h_loc_19869
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (h_arg_197 F c t ϑ v h_arg_7972 h_loc_8282 hW h_loc_1938).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', h_loc_5865⟩ :=
    h_arg_3057 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at h_loc_5865
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min h_loc_17569 (by positivity)
  have h_le_8298 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_1198]; exact_mod_cast Nat.succ_pos _
  have h_loc_10918 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have blo_104 : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have hle_101 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := wed_100 f
    simp only [AbcStatement_1.ht, hd] at h
    have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ has_matrix_derivative_at_ratio] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) has_matrix_derivative_at_ratio.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => hle_101 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_loc_24386 : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have tan_101 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have tangent_size_one_of_height_axioms : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one h_ne_zero_1198]; push_cast; linarith
  have pol_110 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH tan_101]
  have polynomial_relation_iff : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have h_loc_999 : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left h_le_7493 h_loc_999
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right h_le_8298 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 h_loc_999, mul_le_mul_of_nonneg_right tangent_size_one_of_height_axioms (by linarith : (0 : ℝ) ≤ J)]
  have h_loc_5449 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left h_loc_2605 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl h_loc_5449
  have root_relations := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine h_arg_14175 F hd J c t ϑ v u a' b' (h_le_7493.trans ?_) h_arg_7972 (fun g => (hc g).trans ?_) theta_pos_1 wed_100 ?_ h_loc_19869 hW h_loc_1938
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at h_loc_5865
    have h_le_2156 : J ≤ d * J := by nlinarith
    linarith

end w_arith.V.ArithmeticReduction
