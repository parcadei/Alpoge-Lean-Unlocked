import Mathlib
import P.ShiftedMatrixEntry_M56058
import P.DerivationAevalEqSum_M23559
import P.IntegralRemainderMem_M88666
import P.PolynomialRingProperty_M49594

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.WeierstrassReduction_3

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem map_aeval_of_commutes {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem differential_relation_under_embedding (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, admissible_weight_valuation_bound_1, weierstrass_coordinate_data, weierstrass_coordinates, weierstrass_index_1, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2, MvPolynomial.pderiv_X]

theorem derivation_map_rat (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, differential_relation_under_embedding n]

theorem iterate_derivation_map_rat (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivation_map_rat, ih]

theorem aeval_iterate_derivation_variable {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : analytic_parameter_space_1 ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    iterate_derivation_map_rat, MvPolynomial.aeval_map_algebraMap]

theorem top_valuation_eq_one {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem iterate_derivation_first_eq_zero (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : analytic_parameter_space_1 ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from weierstrass_coordinate_deriv_eq_one ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem weierstrass_power_series_relation {F : Type} [Field F] [NumberField F] (N M : ℕ) (analytic_at_of_local_condition : F) (y : Fin 5 → F)
    (h_arg_5196 : Core.IntegralMatrixWitness y M) (hy0 : y 0 = analytic_at_of_local_condition) (h_arg_4596 h_arg_5026 h_arg_6342 : PowerSeries F) (h_arg_1064 : Fin 5 → PowerSeries F)
    (h_loc_8236 : h_arg_4596 = PowerSeries.C analytic_at_of_local_condition + PowerSeries.X)
    (hT : (MarkedLabel (to_laurent_series h_arg_4596)).toAffine.Nonsingular (to_laurent_series h_arg_5026) (to_laurent_series h_arg_6342))
    (h_loc_11950 : addOrderOf (Point.some _ _ hT) = N) (polynomial_valuation_data : 5 ≤ N)
    (h_arg_10653 : ∀ i, to_laurent_series (h_arg_1064 i) = has_deriv_at_matrix_subst (to_laurent_series h_arg_4596) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (h_arg_12509 : ∀ i, h_arg_1064 i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := to_laurent_series h_arg_4596
  let h_loc_18727 : (MarkedLabel ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have h_loc_20745 : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C analytic_at_of_local_condition + Polynomial.X) = ℓ := by
      simp only [g, ℓ, h_loc_8236, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C analytic_at_of_local_condition + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, h_loc_20745, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, to_laurent_series h_arg_5026, to_laurent_series h_arg_6342}
  have h_mem_57 : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : to_laurent_series h_arg_5026 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have h_loc_18099 : to_laurent_series h_arg_6342 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, h_mem_57⟩
  let h_loc_6950 : E := ⟨to_laurent_series h_arg_5026, hxE⟩
  let specialized_y_eq_d : E := ⟨to_laurent_series h_arg_6342, h_loc_18099⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (MarkedLabel lE).toAffine.Nonsingular h_loc_6950 specialized_y_eq_d := by
    have := map_nonsingular (MarkedLabel lE).toAffine (f := φ) Subtype.val_injective h_loc_6950 specialized_y_eq_d
    rw [show (MarkedLabel lE).toAffine.map φ = MarkedLabel ℓ by ext <;> simp [MarkedLabel, exists_adjoin_generator_smul_sq, φ, lE]] at this
    exact this.1 hT
  let level_growth_condition : (MarkedLabel lE).toAffine.Point := Point.some h_loc_6950 specialized_y_eq_d hE
  obtain ⟨m, hinj, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law E (LaurentSeries F) φ lE
  have h_le_4108 : m level_growth_condition = h_loc_18727 := by
    obtain ⟨h', e⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_6950 specialized_y_eq_d hE
    rw [e]; rfl
  have h_loc_20635 : addOrderOf level_growth_condition = N := by
    rw [← addOrderOf_injective m hinj level_growth_condition, h_le_4108]; exact h_loc_11950
  have h_loc_970 : (AddSubgroup.zmultiples level_growth_condition).map m = AddSubgroup.zmultiples h_loc_18727 := by
    rw [AddMonoidHom.map_zmultiples, h_le_4108]; rfl
  haveI : Finite (AddSubgroup.zmultiples level_growth_condition) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, h_loc_20635 ▸ addOrderOf_nsmul_eq_zero level_growth_condition⟩).finite_zmultiples
  have h_loc_3873 : ∀ i, φ (has_deriv_at_matrix_subst lE (AddSubgroup.zmultiples level_growth_condition) i) = has_deriv_at_matrix_subst ℓ (AddSubgroup.zmultiples h_loc_18727) i := by
    intro i
    rw [← map_matrix_subst_deriv φ lE m exists_ad_nilpotent_eigenvector_of_row_pairings hinj, h_loc_970]; rfl
  have h_loc_1640 : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, definable_exists_of_reindexing level_growth_condition, residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder level_growth_condition} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine transcendental_parameter_expansion h_loc_1640 level_growth_condition N M h_loc_20635 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, hne_106, h_loc_19712, h_le_4151⟩ := h_arg_5196 i hi
  refine ⟨G, hne_106, h_loc_19712, ?_⟩
  apply φ.injective
  rw [map_zero, map_aeval_of_commutes φ]
  have h_loc_24996 : φ ∘ ![lE, has_deriv_at_matrix_subst lE (AddSubgroup.zmultiples level_growth_condition) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![h_arg_4596, h_arg_1064 i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h_loc_3873 i]; exact (h_arg_10653 i).symm
  rw [h_loc_24996, ← map_aeval_of_commutes]
  suffices hps : MvPolynomial.aeval ![h_arg_4596, h_arg_1064 i] G = 0 by rw [hps, map_zero]
  let α : analytic_parameter_space_1 ℚ →+* F := (MvPolynomial.aeval y : analytic_parameter_space_1 ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (residue_matrix_condition_6.G.polynomial_ring_property_1 (analytic_parameter_space_1 ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have h_loc_9102 : Ψ (MvPolynomial.X 0) = h_arg_4596 := by
    rw [hΨ, h_loc_8236]
    ext j
    simp only [residue_matrix_condition_6.G.derivation_taylor_series, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from weierstrass_coordinate_deriv_eq_one ℚ]
    · rw [iterate_derivation_first_eq_zero, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have h_loc_7907 : Ψ (MvPolynomial.X i) = h_arg_1064 i := by
    rw [hΨ, h_arg_12509 i]
    unfold residue_matrix_condition_6.G.derivation_taylor_series
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [aeval_iterate_derivation_variable]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [residue_matrix_condition_6.G.derivation_taylor_series, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [h_le_4151 j, smul_zero]
  rw [map_aeval_of_commutes Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![h_arg_4596, h_arg_1064 i] by
    funext k; fin_cases k
    · exact h_loc_9102
    · exact h_loc_7907] at hz

end

end residue_matrix_condition_6.L.WeierstrassReduction_3

namespace residue_matrix_condition_6.L

open Polynomial IntermediateField WeierstrassCurve.Affine WeierstrassReduction_3

theorem period_coordinate_list_holds : period_coordinate_list := by
  intro F _ _ _ N M analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h hlo_200 level_ne_one polynomial_valuation_data h_loc_11950 h_arg_5196
  classical
  have hU : valuation_subring_power_condition (⊤ : ValuationSubring F) analytic_at_of_local_condition N :=
    ⟨top_valuation_eq_one _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), top_valuation_eq_one _ three_ne_zero,
      top_valuation_eq_one _ hlo_200, top_valuation_eq_one _ (sub_ne_zero.2 (Ne.symm level_ne_one))⟩
  obtain ⟨⟨ana_102, hDA, h_le_3963, h_arg_1538⟩, szp_100⟩ := weierstrass_valuation_condition_holds F analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N ⊤ polynomial_valuation_data h_loc_11950 hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top mixed_anticommutator_eq_scaled_delta)
  have H := szp_100 ana_102 hDA h_le_3963 h_arg_1538
  dsimp only at H
  obtain ⟨-, h_loc_8236, hT, h_loc_4730, h_arg_10653, h_arg_12509⟩ := H
  exact weierstrass_power_series_relation N M analytic_at_of_local_condition _ h_arg_5196 rfl _ _ _ _ h_loc_8236 hT h_loc_4730 polynomial_valuation_data h_arg_10653 h_arg_12509
