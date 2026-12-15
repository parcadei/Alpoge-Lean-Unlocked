import P.ExistsUniversalChartOverlap_M42243

noncomputable section
namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open NumberField Height MvPolynomial Module NumberFieldPolynomials_2

namespace number_field_polynomial_solution

theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem coeff_height_nonneg {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ coeffHeight_1 ρ :=
  logHeight_nonneg _

theorem iff_ne_unique_exception {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem weighted_linear_bound_1 {k U q a b hc hz P L bN bL cN extension_set_of_finset : ℝ} (hc0 : 0 ≤ hc) (h_loc_8439 : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (harnack_imaginary_part : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ extension_set_of_finset) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + extension_set_of_finset := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 harnack_imaginary_part
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab h_loc_8439
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end number_field_polynomial_solution

open number_field_polynomial_solution in
theorem number_field_polynomial_solution_exists : number_field_polynomial_solution := by
  intro hDE h_loc_3782 h_le_6322 h_le_5627 h_loc_16911 hUS h_mem_1709 h_lt_921 h_mem_2241 h_mem_130 submodule_integrality h_loc_11725 evaluation_at_injective_places 𝒟 e B C h_le_2615 n ι τ F _ _ _ _ Λ ρ z exists_weighted_homogeneous_monic_relation h_mem_573 hι hτ hhom hΛ house_zero_2
  classical
  obtain ⟨h_loc_20395, h_loc_18716⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, h_le_2559, hmax⟩ := submodule_integrality _ F Sum.isLeft (Sum.elim (indexed_coefficients ρ) z) e (unary_polynomial_degree_bound_1 n)
  obtain ⟨v, wed_100⟩ := hDE _ F _ _ _ S
  have h_lt_414 : j ≤ unary_polynomial_degree_bound_1 n := h_le_2559 ▸ S.D.card_le_univ.trans h_loc_20395
  have h_le_6095 : unary_polynomial_degree_bound_1 n ≤ local_coordinate_height e (unary_polynomial_degree_bound_1 n) j := h_mem_130.1 _ _ _
  have h_loc_22118 : ∀ i, aeval (Sum.elim (indexed_coefficients ρ) z) (exists_universal_chart_overlap ρ i) = 0 := fun i =>
    (h_mem_1709 ι τ F ρ z 0 i).1.trans (house_zero_2 i)
  obtain ⟨htan, h_arg_1701⟩ := h_loc_11725 _ F Sum.isLeft _ e (unary_polynomial_degree_bound_1 n) j S v ι (exists_universal_chart_overlap ρ) wed_100 h_le_2559 hmax h_loc_18716 h_loc_22118
  have h_loc_17349 := (h_le_6322 evaluation_at_injective_places 𝒟 e B C h_le_2615 _ F Sum.isLeft (Sum.elim (indexed_coefficients ρ) z) _ S v (Sum.inr '' Λ) wed_100
    (h_mem_573.imp_right fun h => by rw [h, Set.image_empty]) (h_loc_20395.trans h_le_6095) exists_weighted_homogeneous_monic_relation
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left h_arg_1701
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (coeff_height_nonneg ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, hlo_136⟩ := h_le_5627 h_loc_3782 _ τ F (indexed_coefficients ρ) z _ S v Λ wed_100 hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := h_loc_16911 _ τ F (indexed_coefficients ρ) z _ S (s 0) (h_loc_20395.trans h_le_6095) hs0 (fun t => iff_ne_unique_exception s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (coeff_height_nonneg ρ) (Nat.cast_nonneg _)))
    exact_mod_cast h_mem_130.2.2.1 _ _ (h_mem_130.2.1 e _ j _ h_lt_414)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have hme_109 : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have h_loc_9241 := (h_loc_3782 _ F Sum.isLeft _ _ S v wed_100).1 _ hme_109 rfl
      have h := (h_mem_1709 ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => h_loc_9241 _ rfl)
      rw [htan _ hme_109 rfl i] at h
      exact h.symm
    · have pairing_sub_left := h_mem_2241 _ τ F (indexed_coefficients ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := h_lt_921 _ τ F (indexed_coefficients ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at h_loc_17349
      refine hlo_136.trans (h_loc_17349.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ unary_polynomial_degree_bound_1 n := by
        rw [Fintype.card_sum] at h_loc_20395
        exact_mod_cast (Nat.le_add_right _ _).trans h_loc_20395
      have hnN : (n : ℝ) ≤ local_coordinate_height e (unary_polynomial_degree_bound_1 n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((h_mem_130.2.2.2.2 n).trans h_le_6095)
      have hab : (1 / (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have harnack_imaginary_part : (1 / (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast h_mem_130.2.2.2.1 e B n _ j h_lt_414
      have hC : (C (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast h_mem_130.2.2.2.1 e C n _ j h_lt_414
      have key := weighted_linear_bound_1 (q := q) (P := affine_ratio_height (fun _ => ()) Λ z) (logHeight_nonneg (indexed_coefficients ρ))
        (logHeight_nonneg z) (log_abs_number_field_discr_nonneg_1 F) hκ harnack_imaginary_part hab hB hC
      have hc : logHeight (indexed_coefficients ρ) = coeffHeight_1 ρ := rfl
      rw [hc] at key pairing_sub_left ⊢
      linarith

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
