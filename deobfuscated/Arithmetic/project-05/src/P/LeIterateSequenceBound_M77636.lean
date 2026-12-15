module
public import P.Specialise_M96793
public import P.FieldIndexedFamilyCriterion_M87886
public import P.ExistsIndexFinsetAndFamily_M04444
public import P.PolynomialSpecializationSizeBound_M26876
public import P.BoundedPolynomialCoordinateEstimate_M47922
public import P.LeSizeParameter_M94570
public import P.MapAevalOfCommutes_M04124
public import P.MapAevalInt_M88394
public import P.ExistsNormalizedFamilySimpleRoot_M07644
public import P.PowerSeriesEqConstantOfRelation_M72605
public import P.AevalSpecialise_M69208
public import P.IndependentEvaluationCriterion_M47618
public import P.AddTwoLeMajorant_M48481
public import P.FaltingsCosetBoundSpecialization_M84743
import P.AevalSmulOfHomogeneous_M19194
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.AdjoinEqTopOfConsecutiveOrders_M71365
import P.ExistsAnalyticInverseAdd_M16151
public import P.CoordinateHeightSmul_M98915
public import P.CotangentSpanEqTop_M60912
public import P.ConstantCoeffAevalMvPolynomial_M32329
public import P.CoordinateHeightNonneg_M26918
public import P.HomogeneousFamilyFieldBound_M27052

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1

section Helpers

private theorem le_iterate_sequence_bound (w : ℕ → ℕ) (j m : ℕ) : m ≤ (EffectiveForm_1.sequence_bound_2 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem log_cotangent_criterion : LogCotangent_1.faltings_coset_bound_transfer_2 := by
  classical
  intro G G' blo_104 h_loc_2020 h_lt_1275 h_le_5518 g k _ _ θ r h_arg_4678 _ ρ hhom ω commuting_matrix_polynomial_relation hω hD F _ _ _ z h_loc_24495 hint hns
  have h_loc_1476 := hD.generated_cotangent_of_homogeneous_system
  have h_loc_21843 : w_arith.V.EffectiveForm_1.Num_100 G := blo_104.1
  have hL : w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction G := h_loc_2020 G fun _ => le_rfl
  have h_loc_23042 := hL.norm
  have h_loc_13801 := hL.quotient_jacobian_relation
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_abs_number_field_discr_nonneg_1 F]
  obtain ⟨o, h_loc_3064, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have h_loc_675 : z' o = 1 := by simp [hz', hc, ho]
  have h_loc_20866 : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.filtered_finite_place_log_norm_sum z = ω.filtered_finite_place_log_norm_sum z' := (ω.coordinate_height_smul z hc0).symm
  have h_loc_14984 : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.aeval_smul_of_homogeneous c z
    rw [h_loc_24495 i, mul_zero] at h
    rw [← h]
    congr 1
  have h_loc_21802 : ¬ ω.dyadic_derivation_condition fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.dyadic_derivation_smul_iff _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, h_loc_8065, hB₀, h_arg_10836, h_arg_9223, hP⟩ := exists_normalized_family_simple_root h_loc_1476 F z' o h_loc_675
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have h_loc_18731 : none ∉ T₀ := by simp [hT₀]
  have h_loc_7891 : some o ∉ T₀ := by simp [hT₀]
  have h_le_4159 : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, coordinate_polynomials_1, hj, h_arg_1930, hxs, hbs, h_le_6177, hex⟩ :=
    EffectiveForm_1.exists_index_finset_and_family h_loc_8065 (fun i _ => hB₀ i) (EffectiveForm_1.iterated_growth G)
  set m := (EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G))^[j] (EffectiveForm_1.local_reconstruction_weight g)
  have h_loc_21209 : r + 1 ≤ g := h_loc_1476.succ_rank_le_genus
  have commute_adjoin_of_commute_pow : EffectiveForm_1.local_reconstruction_weight g ≤ m := le_iterate_sequence_bound _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold EffectiveForm_1.local_reconstruction_weight; nlinarith) commute_adjoin_of_commute_pow
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := iterated_weight_bound blo_104 g (finrank ℚ F) j (by omega)
  have h_mem_2282 : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (h_arg_1930 h)
  have h_loc_6085 : ¬ w_arith.V.EffectiveForm_1.Exceptional_1 (G (EffectiveForm_1.growth_step G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold EffectiveForm_1.iterated_growth; omega))
  have h_exists_9 :
      ¬ w_arith.V.EffectiveForm_1.Exceptional_1 (G (max (EffectiveForm_1.size_parameter m) (G (EffectiveForm_1.size_parameter m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold EffectiveForm_1.iterated_growth; omega))
  rw [h_loc_20866, hbc]
  have h_le_213 : 0 ≤ (G' g : ℝ) * ω.filtered_finite_place_log_norm_sum z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.coordinate_height_nonneg z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := EffectiveForm_1.bounded_polynomial_coordinate_estimate h_loc_13801 hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have log_height_nat_cast_le_finrank_mul : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        w_arith.V.EffectiveForm_1.faltings_coset_bound G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (w_arith.V.EffectiveForm_1.faltings_coset_bound G' g (finrank ℚ F) : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left h_le_213
  obtain ⟨w, hw0, h_mem_1890, hw⟩ := exists_power_series_solution_1 T coordinate_polynomials_1 x hxs
  have h_loc_4089 : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := power_series_eq_constant_of_relation (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (h_mem_2282 none h_loc_18731)
      rw [h_le_6177 none h_loc_18731, h_arg_9223, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (h_mem_2282 _ h_loc_7891)
    rw [h_le_6177 _ h_loc_7891, h_arg_10836, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, h_loc_7804, hind⟩ := formal_series_coordinate_lift T coordinate_polynomials_1 x w hw0 h_mem_1890 hw
  have h_loc_7050 : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [h_loc_4089]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.size_parameter m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh eva_108
    refine EffectiveForm_1.polynomial_specialization_size_bound h_loc_23042 h_loc_13801 h_lt_1275 hxs
      (fun i hi => (hbs i hi).mono (EffectiveForm_1.le_size_parameter m)) (hcard.trans (EffectiveForm_1.le_size_parameter m)) _
      hspec ?_ ?_ h_exists_9 h hh ?_
    · convert h_loc_7804 <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert eva_108 <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [h_loc_7050]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, h_mem_190, h_loc_16558, h_loc_1763⟩ :=
    power_series_coordinate_estimate (k := k) T coordinate_polynomials_1 x hxs w hw0 h_mem_1890 hw some o hwo hgen
  have h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_lt_1147⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [aeval_specialize_none θ q x rfl, h_lt_1147]
      exact h_loc_14984 i
    have h_ne_zero_699 : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra eva_108
      exact hnew q (hq.mono (hgm.trans (EffectiveForm_1.le_size_parameter m))) eva_108 hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (specialise_1 θ q) := by
          rw [comp_aeval_apply, h_lt_1147]
          exact congrArg (fun y => aeval y (ρ i)) (funext h_loc_16558)
      _ = 0 := by
          refine (aeval_specialize_none θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h_loc_7050).symm.trans ?_
          convert h_ne_zero_699 <;> exact Subsingleton.elim _ _
  have int_109 : ω.projective_chart_condition_1 Z.o Z.ξ := ⟨by rw [h_mem_190]; exact h_loc_3064, Z.one, h_loc_1613⟩
  have hlo_136 := ω.cotangent_span_eq_top commuting_matrix_polynomial_relation Z int_109
  obtain ⟨I₀, hI₀⟩ := independent_evaluation_criterion _ hlo_136
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I / Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω.generated_cotangent_of_homogeneous_system a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := LogCotangent_1.faltings_coset_bound_specialization h_loc_21843 hL h_le_5518 ω hD z' o h_loc_675 h_loc_3064 T coordinate_polynomials_1 x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_mem_1890 hw h_loc_4089 Z e ν
      h_mem_190 h_loc_16558 h_loc_1763 h_loc_1613 I₀ hI₀ hnew halg h_loc_6085
    have h_le_7000 : (cubic_scaled_iterate_bound G m : ℝ) ≤ G' g := by exact_mod_cast iterated_reconstruction_weight_le blo_104 g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right h_le_7000 (ω.coordinate_height_nonneg z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (HomogeneousCoefficientSystem.homogeneous_family_field_bound field_indexed_family_criterion ω hω h_loc_1476 z' o h_loc_675 h_loc_3064 T coordinate_polynomials_1 x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_mem_1890 hw h_loc_4089
      Z e ν h_mem_190 h_loc_16558 h_loc_1763 h_loc_1613 I₀ hI₀ hnew halg) h_loc_21802

end Corollaries_1.LogCotangent_1
