module
public import P.GrowthDualityHypotheses_M48503
public import P.AlgebraicIndependentIffRat_M57073
public import P.OneMatrixAction_M60378
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.ExistsScalarPreimage_M69894
public import P.ExistsHomogeneousSubstitution_M42211
public import P.ApproximateTranslationWeightBound_M52624
public import P.ExistsIntermediateFieldOfAnnihilators_M08889
public import P.SmoothPresentationScalarExtension_M45019
public import P.RationalEvalOfProjectiveValuation_M19450
public import P.FiniteDerivationApply_M84247
public import P.HeightAlgebraMap_M68954
public import P.ParameterInequality_M97706
public import P.MapAevalInt_M86462

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace growth_duality_local_valuation_bound

private theorem marked_coordinate_relation {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.homogeneous_chart_data g θ) :
    S.homogeneous_chart_data g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469.mono h, h_arg_11062⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : Quo_100 e w t) : Quo_100 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem polynomial_relation_of_specialization {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises_1 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let exists_polynomial_lift_with_support : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ exists_polynomial_lift_with_support (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp exists_polynomial_lift_with_support =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ exists_polynomial_lift_with_support (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ exists_polynomial_lift_with_support (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp exists_polynomial_lift_with_support)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem aeval_eq_zero_of_specialization_1 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem dedekind_bound_of_local_hypotheses {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') (hT : GrowthDualityHypotheses G)
    (h_loc_23519 : growth_duality_valuation_comparison G G') (h_le_6322 : full_locus_witness G) (h_loc_9608 : local_arithmetic_condition_2 G) (h_loc_4848 : local_valuation_property G)
    (h_loc_15266 : integral_coordinate_derivation_witnesses G) (h_mem_603 : polynomial_growth_condition_4 G) (h_loc_14443 : global_valuation_bound_1 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.normalized_at o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous_1 σ)
    (h_ne_zero_788 : ∀ i, Sized_1 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.FieldValuedPoint S.E)
    (hP : P.BaseChangeCompatibility fun l => algebraMap F S.E (z l)) (h_loc_9292 : P.power_series_evaluation_condition σ) :
    ∃ (H : AddSubgroup (S.G.FieldValuedPoint S.E)) (Q : S.G.FieldValuedPoint S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.point_subgroup_condition_1 (G'' g) H ∧ Q.BaseChangeCompatibility (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).power_series_evaluation_condition σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.filtered_finite_place_log_norm_sum z + faltings_coset_bound G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Num_100 G := blo_104.1
  obtain ⟨hlt, -, -, h_loc_11490, hsum, -⟩ := polynomial_presentation_property G hG
  obtain ⟨o, hΛ, ho⟩ := hP.interior_of_base_change
  have h_ne_208 : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with h_arg_1444
  have hPx : P.BaseChangeCompatibility x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.projective_chart_condition_1 o x := ⟨hΛ, by simp [x, h_ne_208], fun i => hPx.polynomial_window_estimate S.homogeneous i⟩
  have h_loc_17434 : ∀ i, aeval x (σ i) = 0 := (hPx.affine_ratio_cover_compatibility hσ).1 h_loc_9292
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_7029, hξ, h_loc_19754, hbasis, h_arg_5009, hspec, h_loc_3318⟩ :=
    sized_polynomial_coordinate_bound hG h_loc_23519 S hS h_ne_zero_788 hx h_loc_17434 le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨auxiliary_coefficient_polynomial, h_loc_19122⟩ : ∃ auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω, auxiliary_coefficient_polynomial.BaseChangeCompatibility ξ :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.field_point_coordinate_condition_1 m auxiliary_coefficient_polynomial o ξ T := ⟨hξ, h_loc_19122, hbasis.1, h_arg_5009⟩
  have h_loc_22687 : S.homogeneous_chart_data m θ := marked_coordinate_relation hgm hS
  have h_loc_15627 : S.homogeneous_chart_data (G m) θ := marked_coordinate_relation (hlt m).le h_loc_22687
  obtain ⟨C, ⟨Γ⟩⟩ := h_loc_9608 S m θ h_loc_22687 Ω auxiliary_coefficient_polynomial o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨exists_recursive_index_condition, η, H, δ, o', b, T', hη, h_loc_15488, h_arg_7293, h_loc_13877, hδ, h_loc_21458, hstab, h_arg_5997⟩ :=
    h_loc_4848 S (G m) θ h_loc_15627 Ω C auxiliary_coefficient_polynomial o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, h_loc_18639, h_loc_4676, T₀, int_109, h_loc_8499⟩ := h_le_6322 S m θ h_loc_22687 K o₁ ζ hgen
  obtain ⟨N, n, h_arg_10390, y, h_le_6503, hy, hint⟩ := h_loc_15266 S (G m) θ h_loc_15627 K₀ Z h_loc_18639 h_loc_4676 T₀ int_109 h_loc_8499 Ω C auxiliary_coefficient_polynomial o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_exists_53, h_arg_8674, h_arg_4287⟩ := intermediate_field_point_criterion S C Γ hN n h_arg_10390 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := h_loc_11490 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := h_loc_11490 2 3 m m (by norm_num) le_rfl
  have h_loc_16641 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (h_loc_11490 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_le_6503).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_loc_13043, h_loc_4783, h_loc_3855⟩ := h_loc_14443 S (G^[3] m) θ (marked_coordinate_relation (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n h_arg_10390
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_loc_16641 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptional_mono_1 h13 (Γ.exceptional_parameter i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_exists_53 j D i⟩) h_arg_8674
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hlo_122, -⟩ := hS
    exact hlo_122.2.2.2.1.trans hgm
  have h_le_3817 : G m ≤ G^[4] m := h_loc_11490 1 4 m m (by norm_num) le_rfl
  have h_loc_19667 : G (G m) ≤ G^[4] m := h_loc_11490 2 4 m m (by norm_num) le_rfl
  have h_loc_10182 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (h_loc_11490 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : FinitelyIndexedField := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let h_loc_8761 : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have h_le_3059 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have h_le_3821 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 h_le_6503 h_loc_10182).1
    have hlo_128 : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 hlo_128).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have map_product_le_add_degree_1 : EB.Inv_100 (G^[4] m) h_loc_8761 := by
    refine ⟨h_le_3059, h_le_3821, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono h_le_3817
    · exact (alg_108 _ ((hy j).2.2.2.1 l).1).mono h_loc_19667
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, RationalSymplecticTransport, h_mem_2369, h_loc_22759, hlo_118, h_loc_14013, h_loc_16687⟩ := h_mem_603 EB (G^[4] m) S.r N S.ω.Λ h_loc_8761 map_product_le_add_degree_1 fun O hO h_loc_12522 => by
    obtain ⟨j, hj⟩ := hint O (fun c => algebra_map_mem_of_rat_mem O hO c) h_loc_12522
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_loc_14994
  set h_loc_6950 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with h_arg_12453
  set modular_invariant_identity : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with h_arg_3703
  have hxF : h_loc_6950 = fun i => algebraMap F S.E (modular_invariant_identity i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : is_specialization_over S.E W h_loc_6950 := by
    have h := specialization_option_cons (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let exists_homogeneous_auxiliary_family : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have h_lt_190 : G m ≤ G^[5] m := h_loc_11490 1 5 m m (by norm_num) le_rfl
  have h_le_2079 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_loc_18131 : EB.Inv_100 (G^[4] m) W := by
    refine ⟨h_le_3059, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.alg_of_size_chart_scalar h_loc_22687 v).mono (((hlt m).le.trans h_le_3817))
      · exact (Γ.size l).mono h_le_3817
  have hquot : ∀ q, Quo_100 (G^[5] m) W (exists_homogeneous_auxiliary_family q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_loc_10182.trans (h_loc_11490 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : exists_homogeneous_auxiliary_family (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quot_of_size_mono h_lt_190 (Γ.exceptional_parameter i b).2
    · exact quot_of_size_mono h_le_2079 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_loc_18131
        ((alg_108 _ ((hy j).2.2.2.1 l).1).mono h_loc_19667) ((hy j).2.2.2.1 l).2)
    · exact quot_of_size_mono h_lt_190 (Γ.quot i)
    · refine ⟨X (some l), 1, ((bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (h_loc_10182.trans (h_loc_11490 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (bombieri_lang_height_conjecture_holds_1 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude hqa hqb h_ne_zero_80 h_loc_13256 using hquot
  choose h_arg_12822 h_arg_98 h_arg_12203 h_le_3226 using fun l => exists_height_bounded_polynomial_relation hu (h_arg_7293 l)
  let exists_polynomial_lift_with_support : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let h_loc_23867 := fun l => (h_arg_12822 l).map exists_polynomial_lift_with_support
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hlo_122, -⟩ := hS
    exact hlo_122.2.2.2.2.2.1.trans hgm
  have h_le_7361 : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have h_loc_6483 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp h_loc_6483).2.1
    have rea_104 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_loc_11490 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_le_6503 rea_104).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (h_loc_11490 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (h_loc_11490 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_le_210 : G^[5] m ≤ G^[6] m := h_loc_11490 5 6 m m (by norm_num) le_rfl
    linarith
  have h_le_550 : G^[5] m ≤ G^[50] m := h_loc_11490 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' h_loc_12469
    have abv_100 := (hsum 6 m _ _ (h_loc_11490 5 6 m m (by norm_num) le_rfl) h_loc_12469).1
    have h7 := (hsum 7 m _ _ abv_100 (h_le_7361.trans (h_loc_11490 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := h_loc_11490 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval h_loc_6950 (rational_matrix_bound_of_similitude q) ≠ 0 := fun q => h_loc_3318 _ ((hqb q).mono h_le_550) (h_ne_zero_80 q)
  have hR : ∀ l, (h_loc_23867 l).eval₂ (aeval exists_homogeneous_auxiliary_family).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval exists_homogeneous_auxiliary_family).toRingHom.comp exists_polynomial_lift_with_support =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval exists_homogeneous_auxiliary_family (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (h_arg_12822 l) (η l) (h_le_3226 l)
  have hlead : ∀ l, aeval (fun q => aeval h_loc_6950 (skew_adjoint_of_hermitian_contraction q) / aeval h_loc_6950 (rational_matrix_bound_of_similitude q)) (h_loc_23867 l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine aeval_ne_zero_of_bounded_ratio_specialization hG (hM _ (h_loc_11490 2 6 m m (by norm_num) le_rfl)) W h_loc_6950 h_loc_3318 skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude (fun q => ⟨hqa q, hqb q⟩) exists_homogeneous_auxiliary_family h_ne_zero_80 h_loc_13256 _
      (((h_arg_98 l).2 _).rename _) ?_
    change aeval exists_homogeneous_auxiliary_family (rename (Sum.inr ∘ Sum.inl) (h_arg_12822 l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (exists_homogeneous_auxiliary_family ∘ (Sum.inr ∘ Sum.inl)) (h_arg_12822 l).leadingCoeff = algebraMap C Ω (aeval Γ.u (h_arg_12822 l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => h_arg_12203 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, h_le_6360, h_lt_62, h_loc_9023, h_loc_13066, hφw, h_arg_3509⟩ :=
    exists_padic_polynomial_transform W h_loc_6950 hWx skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude exists_homogeneous_auxiliary_family hbx h_loc_13256 (fun l => algebraMap C Ω (η l)) h_loc_23867 hR hlead
  have upper_half_plane_twist : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval h_loc_6950 p = algebraMap F S.E (aeval modular_invariant_identity p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let combine_invariant_families : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval modular_invariant_identity (skew_adjoint_of_hermitian_contraction q) / aeval modular_invariant_identity (rational_matrix_bound_of_similitude q)
  have h_loc_4991 : ∀ q, φ ⟨exists_homogeneous_auxiliary_family q, h_lt_62 q⟩ = algebraMap F S.E (combine_invariant_families q) := fun q => by rw [hφw q, upper_half_plane_twist, upper_half_plane_twist, map_div₀]
  have h_loc_16309 : Specialises_1 exists_homogeneous_auxiliary_family combine_invariant_families := point_specialization_of_base_change A φ exists_homogeneous_auxiliary_family h_lt_62 combine_invariant_families h_loc_4991
  have eva_108 : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → Bounded_1 g'' f → aeval exists_homogeneous_auxiliary_family f ≠ 0 →
      aeval combine_invariant_families f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine aeval_ne_zero_of_bounded_ratio_specialization hG (hM g'' hg) W h_loc_6950 h_loc_3318 skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude (fun q => ⟨hqa q, hqb q⟩) exists_homogeneous_auxiliary_family h_ne_zero_80 h_loc_13256 f hf hfw ?_
    have e : (fun q => aeval h_loc_6950 (skew_adjoint_of_hermitian_contraction q) / aeval h_loc_6950 (rational_matrix_bound_of_similitude q)) = algebraMap F S.E ∘ combine_invariant_families :=
      funext fun q => by rw [Function.comp_apply, upper_half_plane_twist, upper_half_plane_twist, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have h_loc_9259 : ∀ l, combine_invariant_families (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← h_loc_4991]; exact h_loc_13066 (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => combine_invariant_families (Sum.inl i)
  have h_loc_20550 : Specialises_1 W' x' := by
    intro f hf
    have h := h_loc_16309 (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_le_2910 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact h_loc_11490 4 5 m m (by norm_num) le_rfl
  have h_loc_7625 : aeval x' hh ≠ 0 := by
    have h := eva_108 (rename Sum.inl hh) (G (G^[3] m)) (h_le_2910.trans (h_loc_11490 5 6 m m (by norm_num) le_rfl)) (h_loc_13043.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => h_loc_4783 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let logarithmic_error_bound_1 : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have h_loc_7912 : h_loc_8761 = exists_homogeneous_auxiliary_family ∘ logarithmic_error_bound_1 := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have h_loc_8273 : Specialises_1 h_loc_8761 (combine_invariant_families ∘ logarithmic_error_bound_1) := by
    intro f hf
    have h := h_loc_16309 (rename logarithmic_error_bound_1 f) (by rw [aeval_rename, ← h_loc_7912]; exact hf)
    rwa [aeval_rename] at h
  have h_loc_9559 : aeval (combine_invariant_families ∘ logarithmic_error_bound_1) hpS ≠ 0 := by
    have h := eva_108 (rename logarithmic_error_bound_1 hpS) (G (G^[4] m)) (h_le_2079.trans (h_loc_11490 5 6 m m (by norm_num) le_rfl)) (h_mem_2369.rename _) (by rw [aeval_rename, ← h_loc_7912]; exact h_loc_22759)
    rwa [aeval_rename] at h
  obtain ⟨LocalConjugateCompatibility, h_mem_894, h_loc_14135⟩ := approximate_translation_weight_bound S.ω z hΛ h_ne_208 RationalSymplecticTransport hlo_118
  have h_loc_300 : ∀ v ∉ LocalConjugateCompatibility, ∃ j, finite_place_coordinate_condition_1 S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v wed_100
    obtain ⟨h_mem_2323, h_mem_1099⟩ := h_mem_894 v wed_100
    have e : (fun l => (combine_invariant_families ∘ logarithmic_error_bound_1) (none, l)) = fun l => z l / z o := funext fun l => h_loc_9259 l
    obtain ⟨j, hj⟩ := h_loc_16687 F (combine_invariant_families ∘ logarithmic_error_bound_1) h_loc_8273 h_loc_9559 v h_mem_2323 (by rw [e]; exact h_mem_1099)
    exact ⟨j, hj⟩
  have hbound := h_loc_3855 F x' h_loc_20550 h_loc_7625 LocalConjugateCompatibility h_loc_300
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), Specialises_1 (exists_homogeneous_auxiliary_family ∘ e) (combine_invariant_families ∘ e) := by
    intro ι₀ e f hf
    have h := h_loc_16309 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let split_variable_equiv : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have h_le_2709 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have rea_104 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_loc_11490 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_le_6503 rea_104).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (h_loc_11490 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose h_loc_7156 h_arg_4881 h_arg_13680 h_loc_7275 using fun i => algebraically_independent_size_estimate hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_le_2709
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_loc_19667) (fun D hD => h_arg_4287 D fun j l => hD (j, l)) i
  have h_loc_5725 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have h_le_3409 : ∀ i, AbcStatement_1.ht (combine_invariant_families (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q))) := by
    intro i
    refine root _ F _ (fun q => combine_invariant_families (split_variable_equiv q)) _ (h_loc_7156 i) (h_arg_4881 i) ?_ ?_
    · obtain ⟨k, hk⟩ := h_arg_13680 i
      refine ⟨k, ?_⟩
      have h := eva_108 (rename split_variable_equiv ((h_loc_7156 i).coeff k)) _ h_loc_5725 (((h_arg_4881 i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have h_mem_2487 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (h_loc_7156 i) (Γ.u i) (h_loc_7275 i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) split_variable_equiv)
      rw [show exists_homogeneous_auxiliary_family ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) split_variable_equiv) =
          fun o => o.elim (exists_homogeneous_auxiliary_family (Sum.inr (Sum.inl i))) (exists_homogeneous_auxiliary_family ∘ split_variable_equiv) from funext fun o => by cases o <;> rfl,
        show combine_invariant_families ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) split_variable_equiv) =
          fun o => o.elim (combine_invariant_families (Sum.inr (Sum.inl i))) (combine_invariant_families ∘ split_variable_equiv) from funext fun o => by cases o <;> rfl] at hs
      exact polynomial_relation_of_specialization hs (h_loc_7156 i) h_mem_2487
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), h_loc_9023 l⟩
  have h_loc_14203 : (fun q => φ ⟨exists_homogeneous_auxiliary_family q, h_lt_62 q⟩) = algebraMap F S.E ∘ combine_invariant_families := funext h_loc_4991
  have h_loc_1472 : (fun q => aeval h_loc_6950 (skew_adjoint_of_hermitian_contraction q) / aeval h_loc_6950 (rational_matrix_bound_of_similitude q)) = algebraMap F S.E ∘ combine_invariant_families :=
    funext fun q => by rw [Function.comp_apply, upper_half_plane_twist, upper_half_plane_twist, map_div₀]
  have h_loc_20849 : ∀ l, aeval combine_invariant_families (h_loc_23867 l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [h_loc_1472, aeval_algebraMap_apply, h0, map_zero]
  have h_loc_24348 : ∀ l, Polynomial.aeval (e l) ((h_loc_23867 l).map (aeval combine_invariant_families).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) combine_invariant_families).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨exists_homogeneous_auxiliary_family q, h_lt_62 q⟩).toRingHom := by
      rw [h_loc_14203]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval combine_invariant_families p) = aeval (algebraMap F S.E ∘ combine_invariant_families) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact h_arg_3509 l
  obtain ⟨F', hF', h_arg_4285, exists_weighted_homogeneous_monic_relation⟩ := exists_intermediate_field_of_annihilators e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => h_loc_20849 l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) combine_invariant_families).toRingHom (h_loc_20849 l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (h_arg_98 l).1), h_loc_24348 l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, h_arg_4285 l⟩
  have h_loc_2533 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have h_loc_12415 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := aeval_eq_zero_of_specialization_1 A φ (fun l => algebraMap C Ω (η l)) h_loc_9023 _ h_loc_12415
    rwa [aeval_map_algebraMap] at h
  have h_loc_15568 : e o = 1 := by
    have h := h_loc_2533 (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.FieldValuedPoint S.E, Q.BaseChangeCompatibility e :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous (fun i => h_loc_2533 _ (hη.2.2 i))
      ⟨o, hη.1, by rw [h_loc_15568]; exact one_ne_zero⟩
  have h_loc_15447 : P.BaseChangeCompatibility fun l => φ ⟨ξ l, h_le_6360 (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, h_le_6360 (some l)⟩) = x := funext fun l => h_loc_13066 (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, h_loc_111⟩ := smooth_presentation_scalar_extension S h_loc_19122 h_loc_15488 h_loc_13877 (by rw [← hδ]; exact h_loc_21458) hstab hσ
    ((h_loc_19122.affine_ratio_cover_compatibility hσ).2 h_loc_19754) A φ (fun l => h_le_6360 (some l)) h_loc_9023 h_loc_15447 hQ
  obtain ⟨hlt', -, -, h_arg_6136, -⟩ := polynomial_presentation_property G' hJ'.1
  have h_le_4540 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_arg_6136 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_arg_6136 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((h_loc_11490 i 50 m m hi le_rfl).trans h_le_7029).trans (h_le_4540 g)
  have hlo_156 : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => h_loc_11490 i 10 m m hi le_rfl
  haveI := hF'
  let mat_105 : Fin Γ.a → F := fun i => combine_invariant_families (Sum.inr (Sum.inl i))
  have h_le_2593 : ∀ l, AbcStatement_1.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, AbcStatement_1.ht (mat_105 i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (mat_105 i)) (yQ l) (h_arg_12822 l) (h_arg_98 l) ?_ ?_
    · simpa only [height_algebra_map] using h
    · refine ⟨(h_arg_12822 l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ mat_105) (h_arg_12822 l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := h_loc_20849 l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval combine_invariant_families (rename (Sum.inr ∘ Sum.inl) (h_arg_12822 l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have spe_100 : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (mat_105 i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨exists_homogeneous_auxiliary_family q, h_lt_62 q⟩).toRingHom.comp exists_polynomial_lift_with_support := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ mat_105) p) =
          aeval (fun q => φ ⟨exists_homogeneous_auxiliary_family q, h_lt_62 q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, h_loc_14203,
          ← aeval_algebraMap_apply]
        rfl
      rw [spe_100, ← Polynomial.eval₂_map]
      exact h_arg_3509 l
  have h_le_4701 : finrank F F' ≤ G^[3] m := by
    have rea_104 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_loc_11490 1 2 m m (by norm_num) le_rfl))
    have ten_101 : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl rea_104).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := exists_weighted_homogeneous_monic_relation
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := ten_101
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    h_arg_5997.2.1, h_arg_5997.1.2.1, h_arg_5997.2.2.1, fun l => (h_arg_5997.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← h_loc_21458]; rfl⟩, hQ, hPQ, h_loc_111, ?_, ?_⟩
  · exact h_le_4701.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with h_arg_3825
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.filtered_finite_place_log_norm_sum z := by
    unfold HomogeneousCoefficientSystem.filtered_finite_place_log_norm_sum
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have h_loc_19600 : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ AbcStatement_1.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have h_mem_1528 : 0 ≤ ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q)) := Finset.sum_nonneg fun _ _ => h_loc_19600 _
  have h_loc_10578 : 0 ≤ ∑ i, AbcStatement_1.ht (mat_105 i) := Finset.sum_nonneg fun _ _ => h_loc_19600 _
  have hY : (d : ℝ) * ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q)) ≤ (G^[10] m : ℝ) * (S.ω.filtered_finite_place_log_norm_sum z + d * Real.log RationalSymplecticTransport) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have finite_prime_condition_of_max_valuation_diff : (d : ℝ) * ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (combine_invariant_families (split_variable_equiv q)) / d) = _
      field_simp
      rfl
    have h_le_3060 : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log RationalSymplecticTransport := Real.log_nonneg (by exact_mod_cast hlo_118)
    have lift_compatibility_1 : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (hlo_156 4 (by norm_num)))
    have h_loc_20609 : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (hlo_156 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.filtered_finite_place_log_norm_sum z + d * Real.log RationalSymplecticTransport := by positivity
    have adj_101 := mul_le_mul_of_nonneg_left h_loc_14135 (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have pol_110 := mul_le_mul_of_nonneg_right lift_compatibility_1 hcs
    have polynomial_relation_iff := mul_le_mul_of_nonneg_right h_loc_20609 (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [finite_prime_condition_of_max_valuation_diff]
    linarith [h_le_3060, hbound]
  have hU : ∑ i, AbcStatement_1.ht (mat_105 i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (hlo_156 7 (by norm_num))
    calc ∑ i, AbcStatement_1.ht (mat_105 i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, AbcStatement_1.ht (combine_invariant_families (split_variable_equiv q))) :=
          Finset.sum_le_sum fun i _ => (h_le_3409 i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, AbcStatement_1.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, AbcStatement_1.ht (mat_105 i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (hlo_156 3 (by norm_num))
    calc ∑ l, AbcStatement_1.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, AbcStatement_1.ht (mat_105 i)) :=
          Finset.sum_le_sum fun l _ => (h_le_2593 l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, AbcStatement_1.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, AbcStatement_1.ht (yQ l) := log_height_le_sum_heights yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (hlo_156 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (hlo_156 1 (by norm_num)))
  have hR' : RationalSymplecticTransport ≤ G^[10] m := h_loc_14013.trans (h_le_2079.trans (hlo_156 5 (by norm_num)))
  exact logarithmic_iterate_estimate blo_104 hJ' h_le_7029 hc hD (h_le_4701.trans (hlo_156 3 (by norm_num))) ha hn hlo_118 hR' hY hU hV hL

end growth_duality_local_valuation_bound

open growth_duality_local_valuation_bound in
theorem local_valuation_estimate_2 : growth_duality_local_valuation_bound := by
  intro G G' G'' blo_104 hJ' hT h_loc_23519 h_le_6322 h_loc_9608 h_loc_4848 h_loc_15266 h_mem_603 h_loc_14443 g k _ _ θ r ι ι' _ ρ hρ ω G₀ commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hsize h_loc_11455 K _ _ o ζ
    hgen σ hσ h_ne_zero_788 F E _ _ _ _ _ _ _ _ z P hP h_loc_9292
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact dedekind_bound_of_local_hypotheses blo_104 hJ' hT h_loc_23519 h_le_6322 h_loc_9608 h_loc_4848 h_loc_15266 h_mem_603 h_loc_14443 ⟨k, r, ι, ρ, hρ, ω, G₀, commuting_matrix_polynomial_relation, nonvanishing_on_closed_ball_of_frequently, E⟩
    ⟨inferInstance, hsize, h_loc_11455⟩ K o ζ hgen hσ h_ne_zero_788 F z P hP h_loc_9292

end Corollaries_1.LogCotangent_1
