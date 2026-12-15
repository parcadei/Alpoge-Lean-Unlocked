module
public import P.PrimitiveQuotientMapMk_M35964
public import P.LocalizationMapVariable_M83217
public import P.MvPolynomialMulBoundedAdd_M20930
public import P.SiegelFamilyMonicEstimate_M48264
public import P.EffectiveFormBoundMono_M58602
public import P.MapRenameSomeSpec_M43693
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 PolynomialIntegrality
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem PolynomialIntegrality.polynomial_relation_of_rational_presentation {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : specialization_relation (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : compatible_ring_elements (aeval w u) ω) :
    PrimitiveElementPresentation (exists_nearby_value_with_bounded_finset w u ω) (fun j => map_int_coefficients k (base j)) (map_int_coefficients k P) (map_int_coefficients k den) (fun l => (num l).map (map_int_coefficients k))
      (W.map (spec k ω)) := by
  have key := eval_relation_of_cleared_denominators w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := aeval_polynomial_relation w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := aeval_polynomial_relation w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, eval_nested_mv_polynomial, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, map_int_coefficients_aeval, map_rename_some_spec, map_X] at h
  · have hle : exists_nearby_value_with_bounded_finset w u ω ≤ RingHom.ker (fraction_polynomial_eval (W.map (spec k ω)) (map_int_coefficients k den) fun l => (num l).map (map_int_coefficients k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [eval_nested_mv_polynomial, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [eval_nested_mv_polynomial])]
        have hC : fraction_polynomial_eval (W.map (spec k ω)) (map_int_coefficients k den) (fun l => (num l).map (map_int_coefficients k)) (C ω) =
            polynomial_localization_map (W.map (spec k ω)) (map_int_coefficients k den) (Polynomial.C (C ω)) := by
          rw [fraction_polynomial_eval, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [eval_nested_mv_polynomial])]
    simp
  · rw [key P Polynomial.X (by simp [eval_nested_mv_polynomial])]
    simp
end

theorem integral_extension_condition_of_lift : lift_field_comparison_of_equivariant_family := by
  intro G G' hGG' hS hL h_le_5382 hR h_mem_862 h_loc_4218 E g ι _ w u Φ hw hu hΦ exists_weighted_homogeneous_monic_relation hcoeff h_arg_8078 hC k _ ω hk hω
  have hG : Num_100 G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    factorial_cast_ne_zero_of_le (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := h_le_5382 E g ι w hw
  have h_loc_17073 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 h_arg_8078
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact h_loc_17073⟩
  obtain ⟨N, W, den, num, -, -, h_le_6269, h_arg_9239, h_loc_14399, stable_subspace_of_commuting_span, hnum⟩ :=
    algebraic_siegel_value_bound G hG hS h_mem_862 E g ι w u hw hu hζ M
  obtain ⟨c, h_arg_11130, hc'⟩ := siegel_family_monic_estimate G hG hS hL E g ι w u Φ hw hu hΦ exists_weighted_homogeneous_monic_relation hcoeff h_arg_8078 hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at stable_subspace_of_commuting_span hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : compatible_ring_elements (aeval w u) ω') =>
    polynomial_relation_of_rational_presentation w u M.base P den num W stable_subspace_of_commuting_span hnum k' ω' hr
  have scaled_root_bound := specialization_of_prime_zero_loci w u Φ hΦ h_arg_8078 hC k ω hω
  have h_loc_18062 : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' h_loc_10146
    refine (maps ℂ ω' (specialization_of_prime_zero_loci w u Φ hΦ h_arg_8078 hC ℂ ω' h_loc_10146)).irreducible (stable_subspace_of_commuting_span.1.map _) ?_ ?_ (hC ω' h_loc_10146)
    · rw [stable_subspace_of_commuting_span.1.natDegree_map]; exact stable_subspace_of_commuting_span.2.1
    · exact fun h => h_loc_14399 (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.le_iterate_of_growth 40 g
  have h_le_6000 : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.iterate_le_size_add_mul (i := 1) (j := 40) (by norm_num) le_rfl)
  have h_loc_5212 : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    h_loc_4218 (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact h_le_6000) (exists_weighted_homogeneous_monic_relation.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) stable_subspace_of_commuting_span.1 h_le_6269 h_loc_18062 k ω h_loc_5212 hω
  have h_ne_zero_847 : map_int_coefficients k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h_loc_14399
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) h_arg_9239.2
    have eva_108 : ((den.coeff m : ℤ) : k) ≠ 0 :=
      int_cast_ne_zero_of_factorial_ne_zero hm (hle.trans (hG.two_pow_succ_le_of_scale_separation (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply eva_108
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with h_arg_4937
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.lev_100 (i := 1) le_rfl (hG.add_two_le_majorant_1 g)
    have h2 : G^[2] g ≤ G^[42] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.le_iterate_of_growth 42 g
  have h_le_3485 : ((G s)! : k) ≠ 0 := by
    rw [h_arg_4937, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have h_loc_20839 : Polynomial.aeval ω c = 0 := scaled_root_bound c h_arg_11130
  have h_loc_10139 := hc' k ω (fac 10 (by norm_num)) hω
  have h_loc_19941 : ∀ h₀ h' : MvPolynomial ι ℤ, Bounded_1 s h₀ → Bounded_1 s h' →
      (∀ x : MvPolynomial ι ℚ, map_int_coefficients ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {map_int_coefficients ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {map_int_coefficients ℚ h₀}) →
      ∀ x, map_int_coefficients k h' * x ∈ exists_nearby_value_with_bounded_finset w u ω ⊔ Ideal.span {map_int_coefficients k h₀} →
        x ∈ exists_nearby_value_with_bounded_finset w u ω ⊔ Ideal.span {map_int_coefficients k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => siegel_family_polynomial_bound G hG hL hR E g s ι w u hw hs c h_arg_11130 h₀ h' hh₀ hh' hq k ω h_le_3485 h_loc_20839 h_loc_10139 x hx
  have independent_tuple_derivation_criterion : ∀ h' : MvPolynomial ι ℤ, Bounded_1 s h' → aeval w h' ≠ 0 →
      ∀ x, map_int_coefficients k h' * x ∈ exists_nearby_value_with_bounded_finset w u ω → x ∈ exists_nearby_value_with_bounded_finset w u ω := by
    intro h' hb eva_108 x hx
    have hq : ∀ x : MvPolynomial ι ℚ, map_int_coefficients ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {map_int_coefficients ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {map_int_coefficients ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [aeval_map_integer_coefficients] at h1) eva_108
      · exact h1
    have analytic_polynomial_condition_of_special_linear : Bounded_1 s (0 : MvPolynomial ι ℤ) := (bombieri_lang_height_conjecture_holds_1 ι ι s s 0 0).2.1
    have := h_loc_19941 0 h' analytic_polynomial_condition_of_special_linear hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, Bounded_1 (G^[40] g) (M.base j) := fun j =>
    effective_form_bound_mono (hG.iterate_le_size_add_mul (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have h_loc_14423 : Bounded_1 s (aeval M.base den) := by
    have h1 := (bombieri_lang_height_conjecture_holds_1 (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 h_arg_9239 M.base hbase
    refine effective_form_bound_mono ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.mat_101 le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.lev_100 h3 h2
    exact h4
  have h_ne_zero_418 : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← aeval_map_integer_coefficients]
    intro h0
    exact h_loc_14399 (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (exists_nearby_value_with_bounded_finset w u ω).IsPrime := by
    refine (maps k ω scaled_root_bound).is_prime_of_regular_denominator (stable_subspace_of_commuting_span.1.map _) hirr h_ne_zero_847 fun x hx => ?_
    refine independent_tuple_derivation_criterion (aeval M.base den) h_loc_14423 h_ne_zero_418 x ?_
    rwa [map_int_coefficients_aeval]
  refine ⟨hprime, fun h hh h_arg_11440 => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have eva_108 : aeval w h ≠ 0 := fun h0 => h_arg_11440 (RingHom.mem_ker.2 h0)
    have h1 := independent_tuple_derivation_criterion h (effective_form_bound_mono hgs hh) eva_108 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have eva_108 : aeval w h ≠ 0 := fun h0 => h_arg_11440 (RingHom.mem_ker.2 h0)
    exact h_loc_19941 h h' (effective_form_bound_mono hgs hh) (effective_form_bound_mono hgs hh') (fraction_mem_rat_adjoin w h h' eva_108 H) x hx

end w_arith.number_field_absolute_value_condition_33
