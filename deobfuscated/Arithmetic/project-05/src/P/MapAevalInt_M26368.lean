module
public import P.NonarchimedeanPlaceBound_M37235
public import P.FieldExtensionGrowthCondition_M26613
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AlgebraicIndependentIffRat_M57073
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.EffectiveFormBoundMono_M78351
public import P.ExistsScalarPreimage_M69894
public import P.MapAevalInt_M86462
public import P.RationalEvalOfProjectiveValuation_M19450
public import P.FiniteDerivationApply_M84247
public import P.ExistsIntermediateFieldOfAnnihilators_M08889
public import P.HeightAlgebraMap_M68954
public import P.FormallyEtaleDerivationExtension_M25773
public import P.IsAlgebraicAdjoinOfAlgOfSize_M38237
public import P.PointSubgroupInclusion_M53964
public import P.AevalSpecialise_M88884
public import P.LinearRelationsBaseChange_M38682
public import P.HomogeneousPointCoordinateRelation_M09703
public import P.ArithmeticActionCoordinates_M10621
public import P.FieldPointCoordinateCondition_M02327
public import P.CompareProjectivePointCoordinates_M42725
public import P.AlgOfSizeCompEquiv_M48269
public import P.SpecializationOfNonzeroCoeff_M29700

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1 growth_duality_local_valuation_bound
theorem map_aeval_int {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (hG : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, Alg_102 g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : Bounded_1 g q) : Alg_102 (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, Pol_100.PolynomialDescent_2.bounded_of_variable_or_constant.mono (Nat.zero_le g), by simp, by simp⟩

theorem specialization_of_alg_hom {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : is_specialization_over E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem algebraic_size_under_embedding {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : Exceptional_1 g fun _ : Unit => c) : Alg_102 g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem mul_one_add_bound_of_scaled_le {y f r1 c1 s S₁ f₁ c2 D₁ curve_point_vanishing_of_fiber_hypotheses L integer_ring_criterion_of_saturation : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (eq_zero_of_rat_mul_integral : 0 ≤ f)
    (hf : f ≤ integer_ring_criterion_of_saturation) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (nor_101 : 0 ≤ c2) (h_le_6526 : D₁ ≤ curve_point_vanishing_of_fiber_hypotheses * L) (hL : 1 ≤ L) :
    y ≤ integer_ring_criterion_of_saturation * (r1 * (c1 * (1 + c2 * (1 + curve_point_vanishing_of_fiber_hypotheses)))) * L := by
  have h1 : s ≤ c2 * (1 + curve_point_vanishing_of_fiber_hypotheses) * L := by
    have finite_place_sum_of_projective_image : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + curve_point_vanishing_of_fiber_hypotheses * L) := mul_le_mul_of_nonneg_left (by linarith) nor_101
    have h3 : c2 * (1 + curve_point_vanishing_of_fiber_hypotheses * L) ≤ c2 * (1 + curve_point_vanishing_of_fiber_hypotheses) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + curve_point_vanishing_of_fiber_hypotheses)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ integer_ring_criterion_of_saturation * (r1 * (c1 * ((1 + c2 * (1 + curve_point_vanishing_of_fiber_hypotheses)) * L))) := by
    have abv_100 : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ integer_ring_criterion_of_saturation * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf abv_100
      _ ≤ integer_ring_criterion_of_saturation * (r1 * (c1 * ((1 + c2 * (1 + curve_point_vanishing_of_fiber_hypotheses)) * L))) := by
        have hlo_110 : 0 ≤ integer_ring_criterion_of_saturation := eq_zero_of_rat_mul_integral.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = integer_ring_criterion_of_saturation * (r1 * (c1 * (1 + c2 * (1 + curve_point_vanishing_of_fiber_hypotheses)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem exists_metric_segment_extension {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') (hT : GrowthDualityHypotheses G)
    (h_loc_23519 : growth_duality_valuation_comparison G G') (h_le_6322 : full_locus_witness G) (submodule_integrality : has_bounded_valuations G) (hFE : number_field_local_bound_3 G)
    (h_loc_6413 : smul_action_difference_mem_subgroup G) (h_loc_9608 : local_arithmetic_condition_2 G) (h_loc_15266 : integral_coordinate_derivation_witnesses G) (h_loc_14443 : global_valuation_bound_1 G)
    (h_le_13 : number_field_place_condition_4 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.normalized_at o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous_1 σ)
    (h_ne_zero_788 : ∀ i, Sized_1 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.FieldValuedPoint S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (h_loc_9292 : P.power_series_evaluation_condition σ) (hn : n ≠ 0) (hz : (n • P).BaseChangeCompatibility fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.FieldValuedPoint S.E)) (Q : S.G.FieldValuedPoint S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.point_subgroup_condition_1 (G'' (g + finrank ℚ F)) H ∧ Q.BaseChangeCompatibility (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).power_series_evaluation_condition σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Num_100 G := blo_104.1
  obtain ⟨hlt, -, -, h_loc_11490, hsum, -⟩ := polynomial_presentation_property G hG
  set d := finrank ℚ F with h_arg_3825
  obtain ⟨o, x, hx, hPx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  have h_loc_17434 : ∀ i, aeval x (σ i) = 0 := (hPx.affine_ratio_cover_compatibility hσ).1 h_loc_9292
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_7029, hξ, h_loc_19754, hbasis, h_arg_5009, hspec, h_loc_3318⟩ :=
    sized_polynomial_coordinate_bound hG h_loc_23519 S hS h_ne_zero_788 hx h_loc_17434 (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨auxiliary_coefficient_polynomial, h_loc_19122⟩ : ∃ auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω, auxiliary_coefficient_polynomial.BaseChangeCompatibility ξ :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.field_point_coordinate_condition_1 m auxiliary_coefficient_polynomial o ξ T := ⟨hξ, h_loc_19122, hbasis.1, h_arg_5009⟩
  have h_loc_22687 : S.homogeneous_chart_data m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have exists_strip_exp_power : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => h_loc_11490 i j m m hij le_rfl
  have continuous_matrix_eq : m ≤ G m := (hlt m).le
  obtain ⟨K₀, ist_101, ite_101, ite_102, fou_104, Z, h_loc_18639, h_loc_4676, T₀, int_109, h_loc_8499⟩ := h_le_6322 S m θ h_loc_22687 K o₁ ζ hgen
  have h_loc_23078 : S.number_field_parameter_condition (G m) θ := ⟨h_loc_22687.mono continuous_matrix_eq, hΛ, K₀, ist_101, ite_101, ite_102, fou_104, Z, h_loc_18639, h_loc_4676, T₀, int_109, h_loc_8499⟩
  obtain ⟨Ψ⟩ := hFE S m θ h_loc_22687 Ω auxiliary_coefficient_polynomial o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have h_loc_10722 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [h_loc_10722]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [h_loc_10722]
    have h1 : finrank S.k F ≤ d := by
      rw [h_arg_3825, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans continuous_matrix_eq))
  obtain ⟨V, R, hV, h_arg_5454, hlo_118, h_loc_14013, h_arg_8178⟩ := h_loc_6413 S (G m) θ h_loc_23078 Ω auxiliary_coefficient_polynomial o ξ T Ψ F₀ inferInstance hF₀
  have h_le_2365 : ∀ e, e ≤ G^[50] m → projective_valuation_matrix_condition e ξ T x := fun e he => projective_condition_of_nonvanishing hspec hbasis.1 fun H hH hW => by
    have h := h_loc_3318 (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.arithmeticAction_1 τ (n • P) = n • P := by
    intro τ hτ
    have h := arithmetic_action_coordinates S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have h_inj_100 : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.arithmeticAction_1 τ P - P) ∈ Ψ.H :=
    h_arg_8178 P x n hPx (h_le_2365 _ (exists_strip_exp_power 2 50 (by norm_num))) hn hfix
  have par_101 : m ≤ G^[2] m := exists_strip_exp_power 0 2 (by norm_num)
  obtain ⟨o', coordinate_values, T', h_arg_11700, h_loc_5075, h_loc_20789⟩ := smooth_presentation_growth_bound hT submodule_integrality hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans par_101)) (hSP.mono par_101) hbasis hlo_118 h_loc_14013
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (exists_strip_exp_power 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := h_loc_9608 S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • auxiliary_coefficient_polynomial) o' coordinate_values T' h_arg_11700 h_loc_5075
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, h_arg_10390, y, h_le_6503, hy, hint⟩ := h_loc_15266 S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z h_loc_18639 h_loc_4676 T₀
    (int_109.mono (exists_strip_exp_power 1 5 (by norm_num))) h_loc_8499 Ω C (R • auxiliary_coefficient_polynomial) o' coordinate_values Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', h_arg_11700.1.1, by rw [h_arg_11700.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_exists_53, h_arg_8674, h_arg_4287⟩ := intermediate_field_point_criterion S C Γ hN nn h_arg_10390 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, h_mem_2277, h_loc_14338, hunit, hloc⟩ := exists_chart_denominator_outside_prime ξ x hspec
  have h_loc_23376 : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → Alg_102 e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => local_presentation_of_projective_valuation (h_le_2365 e he) hbasis.1 φ hloc a hs h0
  let EB : FinitelyIndexedField := ⟨Ω, T, fun t : T => ξ t, (S.algebraic_independent_iff_rat _).1 hbasis.1⟩
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := hT.1.1
  have h_loc_15447 : P.BaseChangeCompatibility fun l => φ ⟨ξ l, h_mem_2277 l⟩ := by
    convert hPx using 1
    exact funext h_loc_14338
  obtain ⟨h_arg_9733, h_arg_10551⟩ := homogeneous_point_coordinate_relation S φ hunit h_mem_2277 h_loc_19122 h_loc_15447 R h_arg_11700.2.1 h_arg_11700.1.2.1 fun a l dependent_of_height_axioms => by
    have eva_108 : coordinate_values l ≠ 0 := right_ne_zero_of_mul_eq_one dependent_of_height_axioms
    have ha : (a : Ω) = (coordinate_values l)⁻¹ := eq_inv_of_mul_eq_one_left dependent_of_height_axioms
    refine h_loc_23376 a (G^[4] m) (exists_strip_exp_power 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero eva_108)
    rw [ha]
    exact ((h_mem_1466 EB _ _ _ (h_loc_20789 l) (h_loc_20789 l)).2.2.2.1 : Alg_102 (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hlo_122, -⟩ := hS
    exact hlo_122.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => coordinate_values t
  let EB' : FinitelyIndexedField := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) coordinate_values
  have h_le_210 : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (exists_strip_exp_power 5 6 (by norm_num))
  have h_loc_9420 : EB'.Inv_100 (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := exists_strip_exp_power 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.alg_of_size_chart_scalar (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono h_le_210
  have hquot : ∀ j l, Quo_100 (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ h_loc_9420 ((alg_108 _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude hqa hqb h_ne_zero_80 h_loc_13256 using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨coordinate_values l, h_arg_9733 l⟩
  let eval_optional_coordinate : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨coordinate_values l, h_arg_9733 l⟩
  let h_loc_5532 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have h_le_6360 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval eval_optional_coordinate q : A) : Ω) = aeval W' q := fun q => by
    have h := map_aeval_int A.val.toRingHom eval_optional_coordinate q
    have e : A.val.toRingHom ∘ eval_optional_coordinate = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have h_loc_5001 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval eval_optional_coordinate q) = aeval h_loc_5532 q := fun q => by
    have h := map_aeval_int φ.toRingHom eval_optional_coordinate q
    have e : φ.toRingHom ∘ eval_optional_coordinate = h_loc_5532 := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have h_loc_8087 : ∀ l, Alg_102 (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.alg_of_size_chart_scalar (hS.mono (hgk 7)) _
    · exact (h_loc_20789 l).mono (exists_strip_exp_power 3 7 (by norm_num))
  have h_ne_zero_1164 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval eval_optional_coordinate q) ≠ 0 := fun q hq h0 =>
    h_loc_23376 _ (G^[8] m) (exists_strip_exp_power 8 50 (by norm_num))
      (by rw [h_le_6360, ← hsucc 7]; exact alg_of_size_normalized_eval hT.1.2.1 EB W' h_loc_8087 q hq) (by rw [h_le_6360]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (h_ne_zero_1164 _ (hqb j l) (h_ne_zero_80 j l))
    have hu' : ((u : A) : Ω) = aeval W' (rational_matrix_bound_of_similitude j l) := by rw [hu, h_le_6360]
    have e : algebraMap C Ω (y j l) = ((aeval eval_optional_coordinate (skew_adjoint_of_hermitian_contraction j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, h_le_6360, ← h_loc_13256 j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval h_loc_5532 (skew_adjoint_of_hermitian_contraction j l) / aeval h_loc_5532 (rational_matrix_bound_of_similitude j l) := fun j l => by
    have hb := h_ne_zero_1164 _ (hqb j l) (h_ne_zero_80 j l)
    rw [h_loc_5001] at hb
    rw [eq_div_iff hb, ← h_loc_5001, ← h_loc_5001, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_le_6360, h_le_6360, mul_comm]
    exact h_loc_13256 j l
  let h_loc_4037 : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ h_loc_4037
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hlo_122, -⟩ := hS
    exact hlo_122.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : bounded_exceptional_finset (G^[7] m) V₁ := by
    have homogeneous_pred : bounded_exceptional_finset (G^[6] m) h_loc_4037 := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have h_loc_5091 : S.ω.g ≤ G^[5] m := hg1.trans (exists_strip_exp_power 0 5 (by norm_num))
        calc h_loc_4037.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp h_loc_5091).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.exceptional_parameter ib.1 ib.2).1.mono h_le_210
    have h_loc_16982 : bounded_exceptional_finset (G^[6] m) V := hV.mono (exists_strip_exp_power 2 6 (by norm_num))
    exact (h_loc_16982.homogeneous_ideal_linear_specialization homogeneous_pred).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨h_arg_9999, h_loc_10892, h_arg_4712⟩ := h_le_13 (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with h_arg_8554
  have hH : Ψ.H ≤ S.point_subgroup (R • auxiliary_coefficient_polynomial) := point_subgroup_inclusion S Ψ.le Ψ.exists_pow_eq_point hlo_118
  have h_loc_19810 : x' o' = 1 := by
    change φ ⟨coordinate_values o', h_arg_9733 o'⟩ = 1
    rw [show (⟨coordinate_values o', h_arg_9733 o'⟩ : A) = 1 from Subtype.ext h_arg_11700.1.2.1, map_one]
  have h_loc_9709 : is_specialization_over S.E coordinate_values x' := specialization_of_alg_hom A φ coordinate_values h_arg_9733
  have h_mem_1835 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine mem_intermediate_field_of_fixed F₁ fun τ hτ => ?_
    let h_loc_16988 : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have h_loc_11977 : h_loc_16988 ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := h_inj_100 h_loc_16988 h_loc_11977 fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.arithmeticAction_1 h_loc_16988 (R • P) = R • P + R • (S.arithmeticAction_1 h_loc_16988 P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have h_loc_10606 : (R • P + R • (S.arithmeticAction_1 h_loc_16988 P - P)).BaseChangeCompatibility fun l => τ (x' l) := by
      rw [← hact]
      exact arithmetic_action_coordinates S h_loc_16988 h_arg_10551
    have h_loc_4075 : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := h_loc_16988.commutes θ
    have h_ne_zero_910 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval h_loc_5532 q) := fun q => by
      have h := map_aeval_int (τ : S.E →+* S.E) h_loc_5532 q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ h_loc_5532 := funext fun i => by
        rcases i with _ | l
        · exact h_loc_4075.symm
        · rfl
      rw [show τ (aeval h_loc_5532 q) = (τ : S.E →+* S.E) (aeval h_loc_5532 q) from rfl, h, e]
    have hbx : aeval h_loc_5532 (rational_matrix_bound_of_similitude j l) ≠ 0 := by rw [← h_loc_5001]; exact h_ne_zero_1164 _ (hqb j l) (h_ne_zero_80 j l)
    have key := reduce_div_eq S C Γ hH Ψ.exists_pow_eq_point (y j l).2 (by rw [mul_comm]; exact h_loc_13256 j l) h_arg_10551 h_loc_9709
      hs h_loc_10606 (by rw [h_loc_19810, map_one]) hbx (by rw [h_ne_zero_910]; exact (map_ne_zero _).2 hbx)
    rw [h_ne_zero_910, h_ne_zero_910] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have h_le_7091 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := h_le_210; omega
    have h2 : N ≤ G^[6] m := h_le_6503.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have h_le_6345 : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (exists_strip_exp_power 6 7 (by norm_num))
  obtain ⟨hh, h_loc_13043, h_loc_4783, h_loc_3855⟩ := h_loc_14443 S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn h_arg_10390
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_le_7091 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h_le_6345)
    (fun i => (Γ.exceptional_parameter i.1 i.2).1.mono (h_le_210.trans (exists_strip_exp_power 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h_le_6345, (hy j).2.2.1, fun D i => h_exists_53 j D i⟩) h_arg_8674
  have h_loc_24947 : ∀ j l, Alg_102 (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ h_loc_8087 ⟨skew_adjoint_of_hermitian_contraction j l, rational_matrix_bound_of_similitude j l, hqa j l, hqb j l, h_ne_zero_80 j l, h_loc_13256 j l⟩
  have h_mem_1808 : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have h_mem_761 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, h_mem_1808⟩ (Sum.elim (fun ib => ⟨_, h_mem_761 ib.1 ib.2⟩) fun symmetric_lift_of_box => ⟨_, h_mem_1835 symmetric_lift_of_box.1 symmetric_lift_of_box.2⟩)
  let satisfies_lie_constraints : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have h_mem_2132 : ∀ i, algebraMap C Ω (satisfies_lie_constraints i) ∈ A := fun i => by
    rcases i with _ | (ib | symmetric_lift_of_box)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA symmetric_lift_of_box.1 symmetric_lift_of_box.2
  have h_loc_1448 : ∀ i, φ ⟨_, h_mem_2132 i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | symmetric_lift_of_box)
    · have e : (⟨_, h_mem_2132 none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, h_mem_2132 (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have h_loc_13806 : Specialises_1 satisfies_lie_constraints x₁ := by
    intro f hf
    refine point_specialization_of_base_change A φ (fun i => algebraMap C Ω (satisfies_lie_constraints i)) h_mem_2132 x₁ h_loc_1448 f ?_
    have h := map_aeval_int (algebraMap C Ω) satisfies_lie_constraints f
    rw [hf, map_zero] at h
    exact h.symm
  have h_loc_7662 : ∀ i, Alg_102 (G^[8] m) EB.y (algebraMap C Ω (satisfies_lie_constraints i)) := fun i => by
    rcases i with _ | (ib | symmetric_lift_of_box)
    · change Alg_102 _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.alg_of_size_chart_scalar (hS.mono (hgk 8)) _
    · change Alg_102 _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.exceptional_parameter ib.1 ib.2).1
      refine algebraic_size_under_embedding _ ⟨H, h0, hb.mono (h_le_210.trans (exists_strip_exp_power 6 8 (by norm_num))), ?_⟩
      have h := map_aeval_int (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact h_loc_24947 symmetric_lift_of_box.1 symmetric_lift_of_box.2
  have h_ne_zero_113 : aeval x₁ hh ≠ 0 := by
    have h_mem_2487 : aeval (fun i => algebraMap C Ω (satisfies_lie_constraints i)) hh ≠ 0 := by
      have h := map_aeval_int (algebraMap C Ω) satisfies_lie_constraints hh
      change aeval (algebraMap C Ω ∘ satisfies_lie_constraints) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 h_loc_4783
    have hmem : aeval (fun i => algebraMap C Ω (satisfies_lie_constraints i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (satisfies_lie_constraints i)) hh = ((aeval (fun i => (⟨_, h_mem_2132 i⟩ : A)) hh : A) : Ω) :=
        (map_aeval_int A.val.toRingHom (fun i => (⟨_, h_mem_2132 i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := h_loc_23376 ⟨_, hmem⟩ (G^[9] m) (exists_strip_exp_power 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact alg_of_size_normalized_eval hT.1.2.1 EB _ h_loc_7662 hh (h_loc_13043.mono (hsucc 7 ▸ le_rfl))) h_mem_2487
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, h_mem_2132 i⟩ : A)) hh :=
      Subtype.ext (map_aeval_int A.val.toRingHom (fun i => (⟨_, h_mem_2132 i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := map_aeval_int φ.toRingHom (fun i => (⟨_, h_mem_2132 i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, h_mem_2132 i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext h_loc_1448
    rw [h2, e2, ← map_aeval_int] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := h_loc_3855 F₁ x₁ h_loc_13806 h_ne_zero_113 ∅ fun v _ => ⟨⟨0, hN⟩,
    finite_bound_of_coordinate_one hΛ v (o := h_arg_10390 ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (h_arg_10390 ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have h_loc_14222 : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have pol_110 : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (exists_strip_exp_power 0 7 (by norm_num)))
    have h_le_5182 : N ≤ G^[6] m := h_le_6503.trans (hsucc 5).le
    have hlo_151 : S.r + 1 ≤ G^[6] m := hr1.trans (exists_strip_exp_power 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ h_le_5182 hlo_151).2.1
    have h_loc_9582 : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ pol_110 h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (exists_strip_exp_power 1 8 (by norm_num))
    exact (hsum 8 m _ _ h_loc_9582 h1).1
  choose CanonicalAnticommutationRelations h_arg_7550 h_arg_13700 h_loc_10868 using fun l => projective_point_growth_estimate hT hG S Ψ hlo_118 C Γ y h_arg_4287 EB.indep h_loc_14222
    (fun j l => (h_loc_24947 j l).mono (exists_strip_exp_power 8 9 (by norm_num))) (fun l => (Ψ.is_unit_of_invertible_change.2.2 l).mono (exists_strip_exp_power 1 9 (by norm_num))) l
  obtain ⟨A', h_mem_503, φ', h_arg_10227, ring_hom_ext_of_surjective_mod⟩ := specialize_valuation_condition_of_units (h_le_2365 (G m) (exists_strip_exp_power 1 50 (by norm_num))) A φ hunit h_mem_2277
    h_loc_14338 EB.indep Ψ.η Ψ.is_unit_of_invertible_change.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, h_arg_10227 l⟩
  have h_mem_637 : ∀ l, ξ l ∈ A' := fun l => h_mem_503 (h_mem_2277 l)
  have h_loc_6917 : ∀ l, φ' ⟨ξ l, h_mem_637 l⟩ = x l := fun l => (ring_hom_ext_of_surjective_mod ⟨ξ l, h_mem_2277 l⟩).trans (h_loc_14338 l)
  have h_loc_2533 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := specialization_of_alg_hom A' φ' Ψ.η h_arg_10227 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have h_loc_15568 : e o = 1 := by
    have h := h_loc_2533 (X o - 1) (by simp [Ψ.is_unit_of_invertible_change.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.FieldValuedPoint S.E, Q.BaseChangeCompatibility e :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous (fun i => h_loc_2533 _ (Ψ.is_unit_of_invertible_change.1.2.2 i))
      ⟨o, Ψ.is_unit_of_invertible_change.1.1, by rw [h_loc_15568]; exact one_ne_zero⟩
  have h_loc_9137 : P.BaseChangeCompatibility fun l => φ' ⟨ξ l, h_mem_637 l⟩ := by
    convert hPx using 1
    exact funext h_loc_6917
  obtain ⟨hPQ, h_loc_111⟩ := compare_projective_point_coordinates S φ' h_loc_19122 Ψ.is_unit_of_invertible_change.2.1 h_mem_637 h_arg_10227 Ψ.polynomial_component_1 Ψ.le hσ ((h_loc_19122.affine_ratio_cover_compatibility hσ).2 h_loc_19754) h_loc_9137 hQ
  let transform_complex_function : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, h_mem_1835 q.1 q.2⟩
  let shi_101 : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have h_loc_8055 : A.val.toRingHom.comp (aeval shi_101).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [shi_101])
  have h_loc_5317 : φ.toRingHom.comp (aeval shi_101).toRingHom = (aeval fun q => (transform_complex_function q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [shi_101, transform_complex_function, t])
  have h_loc_23339 : ∀ l, (CanonicalAnticommutationRelations l).eval₂ (aeval fun q => (transform_complex_function q : S.E)).toRingHom (e l) = 0 := fun l => by
    let h_loc_488 : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, h_mem_503 (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval h_loc_488).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [h_loc_488])
    have h2 : φ'.toRingHom.comp (aeval h_loc_488).toRingHom = (aeval fun q => (transform_complex_function q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact ring_hom_ext_of_surjective_mod ⟨_, hyA q.1 q.2⟩)
    have h0 : (CanonicalAnticommutationRelations l).eval₂ (aeval h_loc_488).toRingHom ⟨Ψ.η l, h_arg_10227 l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (CanonicalAnticommutationRelations l) (aeval h_loc_488).toRingHom A'.val.toRingHom ⟨Ψ.η l, h_arg_10227 l⟩
      rw [h1] at h
      exact h.trans (h_loc_10868 l))
    have h3 := Polynomial.hom_eval₂ (CanonicalAnticommutationRelations l) (aeval h_loc_488).toRingHom φ'.toRingHom ⟨Ψ.η l, h_arg_10227 l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have h_le_3082 : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have h_loc_23653 : ∀ l, ∃ k, aeval transform_complex_function ((CanonicalAnticommutationRelations l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := h_arg_13700 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval shi_101 ((CanonicalAnticommutationRelations l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((CanonicalAnticommutationRelations l).coeff k) := RingHom.congr_fun h_loc_8055 _
    have hw : ∀ q : Fin N × Fin (S.r + 1), Alg_102 (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (h_loc_24947 q.1 q.2).mono (exists_strip_exp_power 8 11 (by norm_num))
    have hb : Bounded_1 (G^[11] m) ((CanonicalAnticommutationRelations l).coeff k) := ((h_arg_7550 l).2 k).mono h_le_3082
    have hsz' := alg_of_size_normalized_eval hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have log_height_le_of_size_bound : Alg_102 (G^[12] m) EB.y ((aeval shi_101 ((CanonicalAnticommutationRelations l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have eva_108 := h_loc_23376 _ (G^[12] m) (exists_strip_exp_power 12 50 (by norm_num)) log_height_le_of_size_bound (by rw [hc]; exact hk)
    have wed_100 : φ (aeval shi_101 ((CanonicalAnticommutationRelations l).coeff k)) = algebraMap F₁ S.E (aeval transform_complex_function ((CanonicalAnticommutationRelations l).coeff k)) := by
      have h := RingHom.congr_fun h_loc_5317 ((CanonicalAnticommutationRelations l).coeff k)
      rw [map_aeval_int (algebraMap F₁ S.E) transform_complex_function]
      exact h
    rw [wed_100, h0, map_zero] at eva_108
    exact eva_108 rfl
  obtain ⟨F', h_le_4683, integer_constraint_entry, hyv, h_arg_465, h_arg_6149⟩ := monomial_family_arithmetic_bound hT.2.2.2.2.2.2.1 F₁ transform_complex_function e CanonicalAnticommutationRelations h_arg_7550 h_loc_23653 h_loc_23339
  have h_loc_18077 : Q.BaseChangeCompatibility fun l => (integer_constraint_entry l : S.E) := by
    have h : (fun l => (integer_constraint_entry l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, h_arg_6136, -⟩ := polynomial_presentation_property G' hJ'.1
  have h_le_4540 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_arg_6136 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_arg_6136 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((exists_strip_exp_power i 50 hi).trans h_le_7029).trans (h_le_4540 _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have h_le_4637 : finrank F F₁ ≤ G^[8] m := h_loc_10892.trans (hsucc 7).le
  have h_le_852 : S.r + 1 ≤ G^[11] m := hr1.trans (exists_strip_exp_power 0 11 (by norm_num))
  have h_loc_23712 : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left h_le_3082 _).trans (hsum 11 m _ _ le_rfl h_le_852).2.2.1
  have h_le_4701 : finrank F F' ≤ G^[13] m :=
    h_arg_465.trans ((Nat.mul_le_mul_right _ (h_le_4637.trans (exists_strip_exp_power 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl h_loc_23712).2.1)
  have h_le_2842 : m ≤ G^[7] m := exists_strip_exp_power 0 7 (by norm_num)
  have h_le_3791 : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans h_le_2842)).1)
  have h_loc_1463 : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have h_loc_18908 : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have h_le_3454 : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have h_loc_102 : finrank ℚ F₁ ≤ G^[9] m := by
      rw [h_loc_1463]
      exact (hsum 8 m _ _ (hdm.trans (exists_strip_exp_power 0 8 (by norm_num))) h_le_4637).2.1
    exact (hsum 9 m _ _ (exists_strip_exp_power 7 9 (by norm_num)) h_loc_102).1
  have h_loc_10182 : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (exists_strip_exp_power 1 9 (by norm_num))
  have h_le_5335 : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have differential_generating_system_1 : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ h_loc_10182 h_le_3791).1
    have h_loc_4298 : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ h_le_3454 (differential_generating_system_1.trans (exists_strip_exp_power 10 11 (by norm_num)))).2.1
    have h_le_6086 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (h_loc_10182.trans (exists_strip_exp_power 9 12 (by norm_num))) h_loc_4298).1
    have h_le_3504 : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (h_le_5335.trans (exists_strip_exp_power 12 13 (by norm_num))) h_le_6086).2.1
    have h_loc_14485 : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (exists_strip_exp_power 0 14 (by norm_num))) h_le_3504).2.1
    have h_le_1018 : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (exists_strip_exp_power 0 13 (by norm_num))) le_rfl).2.1
    have h_loc_13554 := (hsum 15 m _ _ (h_le_1018.trans (exists_strip_exp_power 14 15 (by norm_num))) h_loc_14485).2.1
    exact h_loc_13554.trans (hto 16 (by norm_num))
  have h_loc_19600 : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ AbcStatement_1.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, AbcStatement_1.ht (transform_complex_function q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have h_loc_9435 : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, AbcStatement_1.ht (transform_complex_function q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (transform_complex_function q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ h_loc_9435]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := mul_one_add_bound_of_scaled_le h_arg_6149 (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [h_loc_18908]; exact_mod_cast Nat.mul_le_mul_left d h_le_4701)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => h_loc_19600 _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) h_arg_4712 hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.alg_of_size_sub
  refine ⟨Ψ.H, Q, F', h_le_4683, integer_constraint_entry, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, auxiliary_coefficient_polynomial - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.polynomial_component_1]; rfl⟩, h_loc_18077, hPQ, h_loc_111, h_le_4701.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
