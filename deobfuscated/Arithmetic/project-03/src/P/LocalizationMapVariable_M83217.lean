module
public import P.MapRenameSomeSpec_M43693

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
open MvPolynomial

theorem localization_map_variable {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    fraction_polynomial_eval V den num (X l) =
      polynomial_localization_map V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [fraction_polynomial_eval]

theorem eval_of_cleared_denominators {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      fraction_polynomial_eval V (map_int_coefficients k den) (fun l => (num l).map (map_int_coefficients k)) (map_int_coefficients k F) *
          polynomial_localization_map V (map_int_coefficients k den) (Polynomial.C (map_int_coefficients k den)) ^ e =
        polynomial_localization_map V (map_int_coefficients k den) (G.map (map_int_coefficients k)) := by
  set L := polynomial_localization_map V (map_int_coefficients k den)
  set exists_valuation_comparison_family := fraction_polynomial_eval V (map_int_coefficients k den) (fun l => (num l).map (map_int_coefficients k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [exists_valuation_comparison_family, L]
  | add p q hp hq =>
    obtain ⟨e1, extend_with_witnesses, h1, h_loc_21736⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * extend_with_witnesses + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at h_loc_21736 h2' ⊢
      linear_combination L (Polynomial.C (map_int_coefficients k den)) ^ e2 * h_loc_21736 + L (Polynomial.C (map_int_coefficients k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (map_int_coefficients k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (map_int_coefficients k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := polynomial_denominator_data V (map_int_coefficients k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (map_int_coefficients k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, exists_valuation_comparison_family, localization_map_variable] at h' ⊢
      linear_combination (L ((num l).map (map_int_coefficients k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (map_int_coefficients k den))) *
          L (Polynomial.C (map_int_coefficients k den))) * h' + L (G.map (map_int_coefficients k)) * L ((num l).map (map_int_coefficients k)) * hinv

theorem eval_relation_of_cleared_denominators {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : specialization_relation ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : compatible_ring_elements ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (h_loc_3372 : aeval w F = eval_nested_mv_polynomial ζ t x Q) :
    fraction_polynomial_eval (W.map (spec k ω)) (map_int_coefficients k den) (fun l => (num l).map (map_int_coefficients k)) (map_int_coefficients k F) =
      polynomial_localization_map (W.map (spec k ω)) (map_int_coefficients k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := eval_of_cleared_denominators w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := polynomial_localization_map V (map_int_coefficients k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with h_arg_11003
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : eval_nested_mv_polynomial ζ t x H = 0 := by
    simp only [eval_nested_mv_polynomial] at h_loc_3372
    simp only [eval_nested_mv_polynomial, h_arg_11003, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← h_loc_3372]
    linear_combination -hK
  have polynomial_condition_6 : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have exists_weighted_homogeneous_monic_relation := Polynomial.natDegree_modByMonic_lt H hW.1 polynomial_condition_6
  have height_ratio_le := Polynomial.modByMonic_add_div H W
  have hR : eval_nested_mv_polynomial ζ t x (H %ₘ W) = 0 := by
    have e1 : eval_nested_mv_polynomial ζ t x H = eval_nested_mv_polynomial ζ t x (H %ₘ W) + eval_nested_mv_polynomial ζ t x W * eval_nested_mv_polynomial ζ t x (H /ₘ W) := by
      conv_lhs => rw [← height_ratio_le]
      simp only [eval_nested_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have h_loc_23653 := hW.2.2.2 (H %ₘ W) exists_weighted_homogeneous_monic_relation hR k ω hω
  have h_loc_21044 : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have h_loc_2998 : L (H.map (spec k ω)) = 0 := by
    rw [← height_ratio_le, Polynomial.map_add, h_loc_23653, zero_add, Polynomial.map_mul, map_mul, ← hV, h_loc_21044, zero_mul]
  have h_loc_24835 : H.map (spec k ω) =
      G.map (map_int_coefficients k) - Polynomial.C (map_int_coefficients k den) ^ e * Q.map (spec k ω) := by
    rw [h_arg_11003, Polynomial.map_sub, Polynomial.map_mul, map_rename_some_spec, map_rename_some_spec,
      Polynomial.map_pow, Polynomial.map_C]
  rw [h_loc_24835, map_sub, map_mul, map_pow, sub_eq_zero] at h_loc_2998
  rw [h_loc_2998, mul_comm (L (Polynomial.C (map_int_coefficients k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (map_int_coefficients k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := polynomial_denominator_data V (map_int_coefficients k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (map_int_coefficients k den)))).pow e
  exact hu.mul_left_inj.mp hL

end w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
