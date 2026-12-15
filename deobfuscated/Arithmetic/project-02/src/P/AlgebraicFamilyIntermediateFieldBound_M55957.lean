module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AlgebraicCoordinateBound_M36200
public import P.CoeAevalIntermediateField_M09401
import P.AlgebraicIndependentIffRat_M57073
import P.EvalTwoOptionEquivLeftEqAeval_M92764

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem map_aeval_option_1 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem algebraic_family_intermediate_field_bound {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, Alg_102 g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (normalized_valuation_condition_2.is_algebraic_adjoin_of_alg_of_size hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem exists_chart_point_over_subfield (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.projective_chart_condition_1 o ξ) (h_loc_21726 : ∀ l, ξ l ∈ K) : ∃ P : S.G.FieldValuedPoint K, P.BaseChangeCompatibility fun l => ⟨ξ l, h_loc_21726 l⟩ := by
  refine HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, h_loc_21726 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem field_point_growth_bound_1 {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_ne_zero_522 : is_finite_valuation G) (S : SmoothHomogeneousPresentation) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.PointSubgroupData g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (SiegelGeometryCoreHypotheses : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, Alg_102 m (fun t : T' => W t) (W i)) (hspec : is_specialization_over S.E W SiegelGeometryCoreHypotheses)
    (h_loc_3318 : ∀ h : MvPolynomial ι ℤ, Bounded_1 (G^[50] m) h → aeval W h ≠ 0 → aeval SiegelGeometryCoreHypotheses h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (h_arg_5937 : Fin (S.r + 1) → ι) (h_arg_11248 : S.G.FieldValuedPoint Ω₁)
    (h_le_8707 : h_arg_11248.BaseChangeCompatibility fun l => W (h_arg_5937 l)) (h_arg_3706 : S.ω.projective_chart_condition_1 o fun l => W (h_arg_5937 l)) (x : S.G.FieldValuedPoint S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.BaseChangeCompatibility w) (h_le_6741 : ∀ l, SiegelGeometryCoreHypotheses (h_arg_5937 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : projective_valuation_matrix_condition e ξ T w) :
    ∃ (h_loc_230 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.FieldValuedPoint Ω₁), Q₀.BaseChangeCompatibility h_loc_230 ∧ S.ω.projective_chart_condition_1 o h_loc_230 ∧ S.binary_witt_polynomials (h_arg_11248 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.point_derivation_coordinate D h_arg_11248 a = 0) → ∀ l, D (h_loc_230 l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.point_derivation_coordinate D h_arg_11248 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (h_arg_5937 t)) ∧ ∀ l, Alg_102 g (fun t : T => W (h_arg_5937 t)) (h_loc_230 l) := by
  classical
  obtain ⟨h_loc_10913, h_loc_17812, h_arg_302, h_loc_25209⟩ := Ψ.sized
  have h_measurable_43 : G m ≤ G^[50] m := by
    have h := hG.iterate_le_size_add_mul (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_loc_23250 : projective_valuation_matrix_condition (G m) W T' SiegelGeometryCoreHypotheses := projective_condition_of_nonvanishing hspec hind fun h hb => h_loc_3318 h (hb.mono h_measurable_43)
  have h_loc_22970 : W (h_arg_5937 o) = 1 := h_arg_3706.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (h_arg_5937 o) - 1) (by simp [h_loc_22970])
    rw [← h_le_6741 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.binary_witt_polynomials P := (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_17812 hxw h_loc_10913.2.1 hwo).2 hgen.1
  have hPs : P.Specialises_1 S.E h_arg_11248 :=
    h_ne_zero_522 S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' SiegelGeometryCoreHypotheses hcard hind h_loc_23250 h_arg_11248 x (fun l => X (h_arg_5937 l))
      (fun l => W (h_arg_5937 l)) (by simpa using h_le_8707) (by simpa [h_le_6741] using hxw) h_le_8707 (fun l => hsize (h_arg_5937 l)) hx
  have h_loc_1708 : is_specialization_over S.E ξ fun l => W (h_arg_5937 l) :=
    (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_17812 h_le_8707 h_loc_10913.2.1 h_loc_22970).1 hPs
  have h_loc_16367 : AlgebraicIndependent ℚ fun t : T => W (h_arg_5937 t) := by
    by_contra h_linIndep_45
    have h_loc_13300 : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 hind
    have extended_function_family : FinitelyIndexedField.Inv_100 { K := Ω₁, τ := T', y := fun t : T' => W t, indep := h_loc_13300 } m
        (fun t : T => W (h_arg_5937 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := (hT.1.2.2.1 : Pol_100.pol_104 G) _ m T _ extended_function_family h_linIndep_45
    refine hgen.2 ⟨H, h_ne_zero_173, h_loc_24104.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => h_arg_5937 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact h_loc_9833)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, h_le_6741] using h1
  have h_loc_6808 : AlgebraicIndependent S.E fun t : T => W (h_arg_5937 t) := (S.algebraic_independent_iff_rat _).2 h_loc_16367
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have h_loc_21726 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have h_le_6294 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    algebraic_family_intermediate_field_bound h_arg_302 Ψ.is_unit_of_invertible_change.2.2
  obtain ⟨f, hf⟩ := algebraic_coordinate_bound ξ (fun l => W (h_arg_5937 l)) T
    (fun l => normalized_valuation_condition_2.is_algebraic_adjoin_of_alg_of_size h_arg_302 (h_loc_25209 l)) h_loc_1708 h_loc_6808 K h_loc_21726 hK
  obtain ⟨ArithmeticAnalyticParametrization, hPK⟩ := exists_chart_point_over_subfield S K h_loc_10913 h_loc_21726
  obtain ⟨differential_regularity, h_ne_zero_467⟩ := exists_chart_point_over_subfield S K Ψ.is_unit_of_invertible_change.1 h_le_6294
  have h_loc_19951 : S.G.map S.homogeneous (K.val.restrictScalars S.k) ArithmeticAnalyticParametrization = P :=
    (S.G.base_change_compatibility_map S.homogeneous _ hPK).ext h_loc_17812
  have h_loc_23490 : S.G.map S.homogeneous (K.val.restrictScalars S.k) differential_regularity = Ψ.Q :=
    (S.G.base_change_compatibility_map S.homogeneous _ h_ne_zero_467).ext Ψ.is_unit_of_invertible_change.2.1
  have h_loc_11087 : h_arg_11248.BaseChangeCompatibility fun l => f ⟨ξ l, h_loc_21726 l⟩ := by simpa only [hf] using h_le_8707
  have h_loc_20818 : S.G.map S.homogeneous (f.restrictScalars S.k) ArithmeticAnalyticParametrization = h_arg_11248 :=
    (S.G.base_change_compatibility_map S.homogeneous _ hPK).ext h_loc_11087
  obtain ⟨Q₀, h_monic_37⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) differential_regularity = Q₀ := ⟨_, rfl⟩
  have h_loc_2388 : Q₀.BaseChangeCompatibility fun l => f ⟨Ψ.η l, h_le_6294 l⟩ := h_monic_37 ▸ S.G.base_change_compatibility_map S.homogeneous _ h_ne_zero_467
  refine ⟨fun l => f ⟨Ψ.η l, h_le_6294 l⟩, Q₀, h_loc_2388, ⟨Ψ.is_unit_of_invertible_change.1.1, ?_, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate S.homogeneous h_loc_2388⟩,
    ?_, fun D hD l => ?_, fun v => ?_, h_loc_16367, fun l => ?_⟩
  · change f ⟨Ψ.η o, h_le_6294 o⟩ = 1
    rw [show (⟨Ψ.η o, h_le_6294 o⟩ : K) = 1 from Subtype.ext Ψ.is_unit_of_invertible_change.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (ArithmeticAnalyticParametrization - differential_regularity) := by
      rw [map_sub, h_loc_19951, h_loc_23490]
    have h2 : h_arg_11248 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (ArithmeticAnalyticParametrization - differential_regularity) := by
      rw [map_sub, h_loc_20818, h_monic_37]
    rw [h2, S.witt_polynomials_map_invariant, ← Ψ.polynomial_component_1, h1, S.witt_polynomials_map_invariant]
  · exact smooth_presentation_embedding S K f h_loc_17812 h_loc_10913 h_loc_21726 Ψ.lam ⟨Ψ.η l, h_le_6294 l⟩ (fun D' hD' => Ψ.scalar_mul_matrix_eq_zero D' hD' l) h_loc_11087 D hD
  · have e1 := S.homogeneous_eval_iff_derivation K.val ArithmeticAnalyticParametrization v
    rw [h_loc_19951] at e1
    have e2 := S.homogeneous_eval_iff_derivation f ArithmeticAnalyticParametrization v
    rw [h_loc_20818] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := Ψ.is_unit_of_invertible_change.2.2 l
    refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, h_le_6294 l⟩ : K) fun t => ⟨ξ t, h_loc_21726 t⟩) H = 0 :=
      Subtype.val_injective ((map_aeval_option_1 K.val.toRingHom _ _ H).trans h_loc_9833)
    have h := map_aeval_option_1 f.toRingHom (⟨Ψ.η l, h_le_6294 l⟩ : K) (fun t : T => ⟨ξ t, h_loc_21726 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
