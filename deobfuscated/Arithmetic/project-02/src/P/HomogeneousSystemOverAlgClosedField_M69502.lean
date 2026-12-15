module
public import P.ChartIndexOfEmptySupport_M64887
public import P.NormalizedCoefficientValue_M87027
public import P.HomogeneousThetaCoordinateProducts_M86623
public import P.ExistsAlgebraicallyClosedLift_M63108
public import P.ProjectiveChartGeneration_M70351
public import P.ZeroLocusOfPositiveDifferentialRank_M45221
public import P.IntermediateFieldCondition_M54019

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial Module subfield_comparison
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem homogeneous_system_over_alg_closed_field [CharZero k] (h_loc_10705 : intermediate_field_condition_108) (hρ : Homogeneous_1 ρ)
    {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) (hω : ω.IntegralSubsetMonomials) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : Homogeneous_1 σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.FieldValuedPoint E} (hP : P.BaseChangeCompatibility fun l => algebraMap F E (z l))
    (hs : (exists_algebraically_closed_lift (transport_coefficient_system (polynomial_family_space σ) ω) (theta_coordinate_products k σ)).dyadic_derivation_condition fun j => algebraMap F E (exists_homogeneous_tensor_poly z (weighted_pair_coefficient σ) j)) :
    ∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ := by
  classical
  obtain ⟨o', K, _, _, ξ, h_loc_20888, h_loc_14389, h_arg_13608, hadj, h_loc_8589, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = one_le_valuation_of_integral_ratios (polynomial_family_space σ) r p := ⟨_, ((one_le_valuation_of_integral_ratios (polynomial_family_space σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, h_loc_3064⟩ := induced_index_condition (S := polynomial_family_space σ) h_loc_20888
  simp only [Equiv.symm_apply_apply] at hnone h_loc_3064
  subst hnone
  have h_loc_22751 : ∀ i, aeval ξ (eqns (S := polynomial_family_space σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using h_loc_8589 (Sum.inl i)
  have h_loc_18536 : ∀ i, aeval ξ (theta_coordinate_products k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using h_loc_8589 (Sum.inr (o, i))
  set ω' := exists_algebraically_closed_lift (transport_coefficient_system (polynomial_family_space σ) ω) (theta_coordinate_products k σ) with h_loc_10146
  have combine_arithmetic_bounds : ω'.projective_chart_condition_1 (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, none)) ξ :=
    ⟨h_loc_20888, h_arg_13608, fun i => by simpa [aeval_map_algebraMap] using h_loc_8589 i⟩
  obtain ⟨m, e, he⟩ := projective_chart_generation (integral_subset_monomials_lift _ (integral_subset_monomials_restrict hω)) combine_arithmetic_bounds hadj hpos hrank
  have height_bihomogeneous_le : ∀ s : polynomial_family_space σ, ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := auxiliary_coordinate_add h_loc_22751 o s
    simp only [h_arg_13608, one_pow] at h0 h1 h2
    set cs := ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.value_1 (sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inr (s, 0))) (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, none)) ξ D =
        ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 1))) * D cs := fun D => normalized_coefficient_value ω s 0 o h_arg_13608 (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.value_1 (sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inr (s, 1))) (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, none)) ξ D =
        -(ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 3))) * cs) * (ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (normalized_coefficient_value ω s 1 o h_arg_13608 (D.restrictScalars k)).trans ?_
      have hu : ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [exists_exponential_counting_parameters, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inr (s, 0))
    set ist_101 := sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inr (s, 1))
    set abs_sum_le_of_forall_le := ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 3)))
    set lam := -(abs_sum_le_of_forall_le * cs) with homogeneous_pred
    have hds : ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : abs_sum_le_of_forall_le ≠ 0 := fun h => by simp [abs_sum_le_of_forall_le, h] at h2
    have h_loc_12721 : ∀ j, algebraMap E K (e j ist_101) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have h_loc_23187 := congrFun hD i0
      have h_loc_21736 := congrFun hD ist_101
      simp only at h_loc_23187 h_loc_21736
      rw [← h_loc_23187, ← h_loc_21736, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j ist_101) / algebraMap E K (e j i0) := by
          rw [h_loc_12721 j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have level_ne_one : lam - 1 = -abs_sum_le_of_forall_le := by linear_combination (-abs_sum_le_of_forall_le) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [level_ne_one, homogeneous_pred, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.value_1 i0 (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := IntegralExtensions_2.is_algebraic_of_derivations_zero hD0
      have exists_weighted_homogeneous_monic_relation := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs exists_weighted_homogeneous_monic_relation))
  have h_loc_8683 : ∀ κ : column_condition (polynomial_family_space σ), ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [h_arg_13608]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := auxiliary_coordinate_add h_loc_22751 o s
      simp only [h_arg_13608, one_pow] at h0 h1 h2
      have hc := height_bihomogeneous_le s
      have hds : ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 1))) = (ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 2))) = 1 - ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 3))) = (ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set h_loc_21930 : Fin (r + 1) → K := fun l => ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (l, none)) with h_arg_2046
  have h_loc_17339 : IntermediateField.adjoin E (Set.range h_loc_21930) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = one_le_valuation_of_integral_ratios (polynomial_family_space σ) r p := ⟨_, ((one_le_valuation_of_integral_ratios (polynomial_family_space σ) r).apply_symm_apply j).symm⟩
    rw [chart_cross_product_identity h_loc_22751 h_arg_13608 l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (h_loc_8683 κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have h_loc_2015 : ω.projective_chart_condition_1 o h_loc_21930 := ⟨h_loc_3064, h_arg_13608, fun i => by
    have := h_loc_22751 (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, h_arg_2046] using this⟩
  have valuation_transfer_of_weights : derivation_image_spanned_over_base (fun (D : Derivation E K K) a => ω.value_1 a o h_loc_21930 D) fun _ => True := by
    refine ⟨m, fun j a => e j (sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.value_1 a (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, none)) ξ D) = fun a => ω.value_1 a o h_loc_21930 D := by
      intro D
      funext a
      exact extended_system_value ω a o h_arg_13608 D
    have hlo_136 : Submodule.span K (Set.range fun j a => algebraMap E K (e j (sum_index_equiv_1 (polynomial_family_space σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hlo_136]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, h_loc_23822⟩ : ∃ Ξ : G.FieldValuedPoint K, Ξ.BaseChangeCompatibility h_loc_21930 :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_loc_2015.2.2 ⟨o, h_loc_3064, by rw [h_loc_2015.2.1]; exact one_ne_zero⟩
  have hsub := h_loc_10705 k r ι ρ hρ ω G hω E K o h_loc_21930 Ξ h_loc_2015 h_loc_23822 h_loc_17339 valuation_transfer_of_weights
  have h_ne_208 : algebraMap F E (z o) ≠ 0 := by simpa [exists_homogeneous_tensor_poly, exi_110] using h_loc_14389
  have hP1 : P.BaseChangeCompatibility fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero h_ne_208) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_loc_12067 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval h_loc_21930 q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, exists_homogeneous_tensor_poly, exi_110, Function.comp_def] using this
  have h_loc_5620 : Ξ.Specialises_1 E P :=
    (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_23822 hP1 h_loc_2015.2.1 (div_self h_ne_208)).2 h_loc_12067
  have h_loc_14439 : ∀ s, ξ (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 0))) = algebraMap F K (weighted_pair_coefficient σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (height_bihomogeneous_le s)
    have := hspec (X (one_le_valuation_of_integral_ratios (polynomial_family_space σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have h_ne_zero_837 : algebraMap F E (z o) ≠ 0 := h_ne_208
    simp [exists_homogeneous_tensor_poly, exi_110, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have h_loc_13581 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (h_loc_23822.affine_ratio_cover_compatibility hσ).2 fun i => normalized_chart_coordinates σ ξ o h_arg_13608 h_loc_14439 h_loc_18536 i
  let H : AddSubgroup (G.FieldValuedPoint E) :=
    { carrier := {b | Ξ.Specialises_1 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact h_loc_5620
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha h_loc_5620 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P h_loc_5620 ha h_loc_5620
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have int_109 := zero_locus_of_positive_differential_rank (E := E) h_loc_17339 hpos
    set Z := zeroLocus E (RingHom.ker (aeval h_loc_21930 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_arg_7554
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval h_loc_21930 q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.FieldValuedPoint E, p.BaseChangeCompatibility x ∧ Ξ.Specialises_1 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_arg_2046, h_arg_13608])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.FieldValuedPoint E, p.BaseChangeCompatibility x :=
        HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval h_loc_21930 (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact h_loc_2015.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, h_loc_3064, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_23822 hp h_loc_2015.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt exists_ad_nilpotent_eigenvector_of_row_pairings using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings x hx
      obtain ⟨hpy, -, hyo⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.exists_nonzero_smul_of_common_image hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_mem_1577 : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (exists_ad_nilpotent_eigenvector_of_row_pairings x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := int_109.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, h_mem_1577 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hσ i
    have := (hb : Ξ.Specialises_1 E (P + b)) (map (algebraMap F E) (σ i)) e' (lie_bracket_eq_zero_of_ne.map _)
      (by rw [aeval_map_algebraMap]; exact h_loc_13581 i)
    rwa [aeval_map_algebraMap] at this

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
