import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace nat_field_of_continuous_polynomial

open MvPolynomial w_arith.V.SchemeSetting_1

theorem value_unique (lie_bracket_space_2 : ded_100) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : ProjectiveImageCriterion L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : point_character_compatible X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : has_value_at X r y v) (h' : has_value_at X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := lie_bracket_space_2 L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem aeval_scale_of_homogeneous {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem derivation_mv_polynomial_aeval {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have h_loc_23221 : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [h_loc_23221, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem exists_fderiv_apply_eq_pderiv {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have h_loc_23221 : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [h_loc_23221, ite_mul]
      ring_nf

theorem cont_diff_aeval_mv_polynomial {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem projective_chart_derivation_condition (lie_bracket_space_2 : ded_100) {K : Type} [Field K] [Algebra ℂ K] {X : ProjectiveImageCriterion ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : AnalyticGroupCoordinatesAtOne X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (wed_100 : ∀ w ∈ S, has_value_at X r (ψ w) (g w)) {wei_121 : Fin n → ℂ} (hw0 : wei_121 ∈ S) :
    ContDiffAt ℂ 1 g wei_121 ∧ ∀ i, has_value_at X (D i r) (ψ wei_121) (fderiv ℂ g wei_121 (Pi.single i 1)) := by
  obtain ⟨h_le_5898, analytic_polynomial_condition_of_special_linear, -⟩ := hc.point wei_121 (hSU hw0)
  obtain ⟨G, H, e, hG, hH, h_ne_zero_173, hr, -⟩ := wed_100 wei_121 hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have h_loc_4955 : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (cont_diff_aeval_mv_polynomial H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds wei_121] F := by
    filter_upwards [h_loc_4955.mem_nhds ⟨hw0, h_ne_zero_173⟩] with w hw
    obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact value_unique lie_bracket_space_2 exists_ad_nilpotent_eigenvector_of_row_pairings (by rw [hb]; exact one_ne_zero) (wed_100 w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have h_diff_43 : ContDiffAt ℂ 1 ψ wei_121 := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have h_loc_20979 : HasFDerivAt ψ (fderiv ℂ ψ wei_121) wei_121 := (h_diff_43.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F wei_121 := by
    rw [hF]
    exact ((cont_diff_aeval_mv_polynomial G).comp_contDiffAt wei_121 h_diff_43).mul
      (((cont_diff_aeval_mv_polynomial H).comp_contDiffAt wei_121 h_diff_43).inv h_ne_zero_173)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', h_le_5580, h_arg_7947⟩ := exists_fderiv_apply_eq_pderiv G (ψ wei_121)
  obtain ⟨H', h_arg_13588, h_arg_13579⟩ := exists_fderiv_apply_eq_pderiv H (ψ wei_121)
  have h_loc_24078 := h_le_5580.comp wei_121 h_loc_20979
  have h_loc_15631 := h_arg_13588.comp wei_121 h_loc_20979
  have hinv := (hasFDerivAt_inv h_ne_zero_173).comp wei_121 h_loc_15631
  have h_diff_80 := h_loc_24078.fun_mul hinv
  set h_loc_16586 : Fin (X.M + 1) → ℂ := fderiv ℂ ψ wei_121 (Pi.single i 1) with hdψ
  have com_102 : fderiv ℂ g wei_121 (Pi.single i 1) =
      (∑ l, aeval (ψ wei_121) (pderiv l G) * h_loc_16586 l) * (aeval (ψ wei_121) H)⁻¹ + aeval (ψ wei_121) G *
        (-((aeval (ψ wei_121) H)⁻¹ ^ 2) * ∑ l, aeval (ψ wei_121) (pderiv l H) * h_loc_16586 l) := by
    have h_cont_86 := h_diff_80.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, h_cont_86.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, h_arg_7947, h_arg_13579, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := lie_bracket_space_2 ℂ K X (ψ wei_121) b h_le_5898 (by rw [analytic_polynomial_condition_of_special_linear]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← aeval_scale_of_homogeneous hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← aeval_scale_of_homogeneous hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, has_value_at X (u l) (ψ wei_121) (ψ wei_121 l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [analytic_polynomial_condition_of_special_linear],
      by simp [hu], by simp [analytic_polynomial_condition_of_special_linear]⟩
  have h_loc_15804 : ∀ l, has_value_at X (D i (u l)) (ψ wei_121) (h_loc_16586 l) := fun l => by
    rw [hu]; exact hc.deriv wei_121 (hSU hw0) i l
  have hvb : has_value_at X (aeval u H)⁻¹ (ψ wei_121) (aeval (ψ wei_121) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, h_ne_zero_173, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [analytic_polynomial_condition_of_special_linear]
  choose h_loc_24055 h_arg_6052 using fun l => (hiff _ _).1 (hvu l)
  choose h_le_3771 h_loc_6776 using fun l => (hiff _ _).1 (h_loc_15804 l)
  obtain ⟨hmb, h_loc_8974⟩ := (hiff _ _).1 hvb
  let paired_splitting_comparison : Fin (X.M + 1) → exists_column_choice_for_det_product q := fun l => ⟨u l, h_loc_24055 l⟩
  let dq : Fin (X.M + 1) → exists_column_choice_for_det_product q := fun l => ⟨D i (u l), h_le_3771 l⟩
  let normalized_inverse_data_of_eval : exists_column_choice_for_det_product q := ⟨_, hmb⟩
  let E : exists_column_choice_for_det_product q := (∑ l, aeval paired_splitting_comparison (pderiv l G) * dq l) * normalized_inverse_data_of_eval +
    aeval paired_splitting_comparison G * (-(normalized_inverse_data_of_eval ^ 2) * ∑ l, aeval paired_splitting_comparison (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval paired_splitting_comparison P : exists_column_choice_for_det_product q) : K) = aeval u P :=
    fun P => comp_aeval_apply paired_splitting_comparison (exists_column_choice_for_det_product q).val P
  have exi_115 : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval paired_splitting_comparison P) = aeval (ψ wei_121) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (paired_splitting_comparison l)) = ψ wei_121 from funext h_arg_6052]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, derivation_mv_polynomial_aeval, derivation_mv_polynomial_aeval]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : exists_column_choice_for_det_product q) = E := Subtype.ext hE
  rw [hsub, com_102]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, exi_115]
  rw [h_loc_8974]
  simp only [dq, h_loc_6776]

end nat_field_of_continuous_polynomial

theorem nat_field_of_continuous_polynomial : field_size_condition := by
  intro lie_bracket_space_2 K _ _ X n b D z U W ψ S r g hc hS hSU wed_100
  exact ⟨fun w hw => (nat_field_of_continuous_polynomial.projective_chart_derivation_condition lie_bracket_space_2 hc hS hSU wed_100 hw).1.contDiffWithinAt,
    fun w hw i => (nat_field_of_continuous_polynomial.projective_chart_derivation_condition lie_bracket_space_2 hc hS hSU wed_100 hw).2 i⟩

end w_arith.uniform_bombieri_lang
