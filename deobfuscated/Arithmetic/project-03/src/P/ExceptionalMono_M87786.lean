module
public import P.Cone_M91212

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype

namespace bound_on_number_field_valuations

theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem specialization_of_discriminant_ne_zero {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : AuxiliaryPolynomialData s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem directional_valuation_bound_of_top (hC : cone_jacobian_level_of_degree_bound) (hS : homogeneous_form_condition_1) (hE : arithmetic_weight_condition)
    (hH : cone_coordinate_log_height_bound) : bound_on_number_field_valuations := by
  intro h_mem_2241 G G' hL hT hSB h_ne_zero_828 E s ρ b ι α β γ _ _ _ _ _ w θ u v T map_product_le_add_degree_1 hcard hy h1 hu wed_100 h_loc_5159 F _ _ x exists_weighted_homogeneous_monic_relation hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := h_ne_zero_828 E s ρ ι α β γ w θ u v T map_product_le_add_degree_1 (by omega) hy h1 hu wed_100
  have h_loc_2306 := h_mem_2241 ι α β γ E.K s (G s) ρ b n w θ u v π h1 h_loc_5159
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine exceptional_mono_1 (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 map_product_le_add_degree_1 hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.lev_100 (hG.le_iterate_of_growth 1 s) le_rfl
    exact ((hG.iterate_le_iterate_add_1 3 h2).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, h_lt_369, hnum⟩ := π.exists_theta_mem_mul_with_smul_identity F x hx hoff
  obtain ⟨i₀, j₀, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, coefficient_linear_map_3, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F t y (Units.mk0 _ hΔ) rfl h_lt_369
  simp only [hx', Option.elim, one_mul] at hunit coefficient_linear_map_3
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have height_cons_one_le_sum : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have has_deriv_at_radial_eval : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, h_lt_369, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have exc_101 : t ≠ 0 := specialization_of_discriminant_ne_zero π hΔ h_lt_369 (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have h_loc_23264 : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h_loc_3106 := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm h_loc_2306
  have h_loc_18029 := hC ι α β γ E.K (G s) ρ n (s + 1)
    (cone_degree_majorant (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have h_le_2196 := hSB _ 1 (s + 1) _ _ _ h_loc_18029 one_pos (by omega) (by omega) (by omega) h_loc_3106 s ρ (by omega)
  have h_le_639 : (π.con_100 (s + 1)).extend_coordinates t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.con_100 (s + 1)).I, aeval ((π.con_100 (s + 1)).extend_coordinates t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [h_le_639]
    erw [map_mul, aeval_flatten_polynomial, h_lt_369, mul_zero]
  have h_exists_128 : ∃ c, aeval ((π.con_100 (s + 1)).extend_coordinates t fun _ => y) ((π.con_100 (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [h_le_639]
    show aeval _ (rename Sum.inl π.Δ * flatten_polynomial_1 (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, aeval_flatten_polynomial, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ has_deriv_at_radial_eval
  have hW : (fun f => aeval ((π.con_100 (s + 1)).extend_coordinates t fun _ => y) ((π.con_100 (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [h_le_639]
    show aeval _ ((flatten_polynomial_1 (π.num (some (v f.1))) * flatten_polynomial_1 (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, aeval_flatten_polynomial, aeval_flatten_polynomial, hnum, hnum]
    rfl
  have hB := h_le_2196 F F exists_weighted_homogeneous_monic_relation t (fun _ => y) hrel h_exists_128 exc_101
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (cone_degree_majorant (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => height_cons_one_le_sum (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [coefficient_linear_map_3 j]; simp [exists_homogeneous_tensor_poly]) hB
  have s1 : s ≤ G^[1] s := hG.le_iterate_of_growth 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.add_two_le_majorant_1 s)
  have mul_106 : 1000 ≤ G^[2] s := hG.thousand_le_majorant s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have h_loc_5274 : G (cone_degree_majorant (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.two_pow_succ_le_of_scale_separation g1
    have e2 : s + 1 ≤ G^[2] s := hG.lev_100 s1 (le_trans (by norm_num) c1)
    have spe_100 : b * (s + 1) ≤ G^[3] s := hG.mat_101 (U (le_trans (by omega) s1) (by norm_num)) e2
    have finite_prime_condition_of_max_valuation_diff : π.F.natDegree * π.wt ≤ G^[2] s := hG.mat_101 (h_loc_23264.trans g1) (hwt.trans g1)
    have integral_polynomial_hypothesis_of_aux_conditions : s + 2 ^ G s ≤ G^[3] s := hG.lev_100 (U s1 (by norm_num)) e1
    have eval_zero_combination_eq_sq : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.lev_100 integral_polynomial_hypothesis_of_aux_conditions spe_100
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.lev_100 eval_zero_combination_eq_sq (U finite_prime_condition_of_max_valuation_diff (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.mat_101 (le_trans (by norm_num) mul_106) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.lev_100 f1 (U (le_trans (by norm_num) mul_106) (by norm_num))
    have map_ring_bifiltration_exp_mul_exp : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.pow_le_span_bounded_monomials f2 (U (le_trans (by norm_num) mul_106) (by norm_num))
    have lie_bracket_matrix_intertwine : s + 1 + 1 ≤ G^[3] s := hG.lev_100 e2 (le_trans (by norm_num) mul_106)
    have bracket_eq_zero_of_fixed : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.mat_101 (U lie_bracket_matrix_intertwine (by norm_num)) (U map_ring_bifiltration_exp_mul_exp (by norm_num))
    have bracket_map_of_fixed_vector : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.two_pow_succ_le_of_scale_separation bracket_eq_zero_of_fixed
    have trace_matrix_mul_vec_eq_zero : card γ * card α ≤ G^[2] s := hG.mat_101 (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : cone_degree_majorant (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.lev_100 (U trace_matrix_mul_vec_eq_zero (by norm_num)) bracket_map_of_fixed_vector
    have hN := hG.lev_100 hcone (U hp0 (by norm_num))
    have h_loc_102 := hG.lev_100 hN (U s1 (by norm_num))
    have hlo_156 := hG.lev_100 h_loc_102 (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.apply_le_iterate_succ hlo_156
  generalize G (cone_degree_majorant (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK h_loc_5274
  have log_height_nat_cast_le_finrank_mul : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have shifted_commutator_sandwich_eq_zero : s * (s * s) ≤ G^[3] s := hG.mat_101 (U s1 (by norm_num)) (hG.mat_101 s1 s1)
    have ad_inclusion_eq : 2 * (s * (s * s)) ≤ G^[4] s := hG.mat_101 (le_trans (by norm_num) (U mul_106 (by norm_num))) shifted_commutator_sandwich_eq_zero
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 2 * (G s + 1) ≤ G^[3] s :=
      hG.mat_101 (le_trans (by norm_num) mul_106) (hG.lev_100 g1 (le_trans (by norm_num) c1))
    have scaled_product_le_scaled_sq : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.lev_100 h_loc_5274 (U ad_inclusion_eq (by norm_num))
    have connected_invariant_open_comparison : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.lev_100 scaled_product_le_scaled_sq (U ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by norm_num))
    have card_orthogonal_set_le := hG.mat_101 (U s1 (by norm_num)) connected_invariant_open_comparison
    exact (card_orthogonal_set_le.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have h_loc_11165 : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast h_loc_11165)
  have exists_square_decomposition_of_quartic : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have analytic_at_of_local_condition : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have exi_119 : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast exists_weighted_homogeneous_monic_relation) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast log_height_nat_cast_le_finrank_mul

end bound_on_number_field_valuations

end w_arith.AbelianHeights_1.GradedOperatorExpansion
