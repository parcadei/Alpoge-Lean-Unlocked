module
public import P.AlgebraicIndependentIffRat_M57073
public import P.OneMatrixAction_M60378
public import P.PolynomialSystemCoefficientBound_M90665
public import P.FiniteOrbitAlgebraicity_M97559
public import P.ExistsScalarPreimage_M93047
public import P.HomogeneousEvalOfCompatiblePoints_M68119
public import P.PolynomialRootSizeBound_M31618
public import P.MapPolynomialSubstitution_M07333

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial w_arith.V.EffectiveForm_1

namespace valued_point_condition

private theorem homogeneous_chart_data_mono {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.homogeneous_chart_data g θ) :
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

private theorem point_bound_of_coordinate_condition {S : SmoothHomogeneousPresentation} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.FieldValuedPoint L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.field_point_coordinate_condition_1 g δ o b T) : S.field_point_coordinate_condition_1 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem map_symm_map_point {S : SmoothHomogeneousPresentation} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.FieldValuedPoint L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.ring_map_comp_compatible S.homogeneous]
  refine HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a)) ?_
  convert HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a using 1
  funext l
  simp

theorem point_action_of_fixing_coordinates {S : SmoothHomogeneousPresentation} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.FieldValuedPoint Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.BaseChangeCompatibility ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.FieldValuedPoint S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.arithmeticAction_1 τ s)) =
      P - S.const Ω (S.arithmeticAction_1 (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.matrix_mul_action_eq_comp_apply, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.ring_map_comp_compatible S.homogeneous, S.G.ring_map_comp_compatible S.homogeneous, hc]


theorem eq_of_base_change_compatibility {S : SmoothHomogeneousPresentation} {L : Type} [Field L] [Algebra S.k L] {a : S.G.FieldValuedPoint L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.BaseChangeCompatibility x) (hy : a.BaseChangeCompatibility y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem point_derivation_coordinate_sub {S : SmoothHomogeneousPresentation} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.FieldValuedPoint K) :
    S.point_derivation_coordinate D (A - B) = S.point_derivation_coordinate D A - S.point_derivation_coordinate D B := by
  funext a
  simp [SmoothHomogeneousPresentation.point_derivation_coordinate, map_sub]

private theorem point_derivation_coordinate_const {S : SmoothHomogeneousPresentation} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.FieldValuedPoint S.E) : S.point_derivation_coordinate D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous p
  have hm := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.projective_chart_condition_1 o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [intermediate_field_condition_108.aeval_alg_hom_apply, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.gram_form_eq_quadratic_of_sum S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.sum_assignment_terms S.homogeneous b _ hm hfo]
  simp [HomogeneousCoefficientSystem.value_1]

private theorem subgroup_of_witt_coordinates (hAC : theta_embedding_of_point_specialization) {S : SmoothHomogeneousPresentation} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.FieldValuedPoint Ω} {H : AddSubgroup (S.G.FieldValuedPoint S.E)}
    (hH : S.binary_witt_polynomials δ = H) (h_mem_412 : H ≤ S.point_subgroup P) (hε : δ.Specialises_1 S.E ε) : S.ThetaRelationEmbedding P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_field_of_definition P
  have hst : S.point_subgroup P = S.point_subgroup P₀ := by
    rw [← hP₀, SmoothHomogeneousPresentation.point_subgroup, SmoothHomogeneousPresentation.point_subgroup, S.witt_polynomials_map_invariant]
  have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition (S.point_subgroup P₀) ε := by
    have h1 := (S.point_condition_iff_specialises δ ε).2 hε
    rw [hH] at h1
    intro q e hq h_mem_816
    exact h1 q e hq fun p hp => h_mem_816 p (hst ▸ h_mem_412 hp)
  have key : S.ThetaRelationEmbedding (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [SmoothHomogeneousPresentation.ThetaRelationEmbedding, S.homogeneous_eval_iff_derivation] using hAC S K₀ Ω P₀ ε hgen nonvanishing_on_closed_ball_of_frequently
  rwa [hP₀] at key

private theorem alg_101 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : Alg_102 m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : Alg_102 m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, map_polynomial_substitution]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem hom_eq_of_fixing_generators {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : Alg_102 m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : Alg_102 m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := map_polynomial_substitution (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, map_polynomial_substitution]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem bounded_prod_leading_coeff {G : ℕ → ℕ} (hG : Num_100 G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, height_polynomial_bound (G^[2] g) (R l)) :
    Bounded_1 (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := Bounded_1.witt_filtration_finset_prod Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem homogeneous_chart_duality_bound {G : ℕ → ℕ} (hAC : theta_embedding_of_point_specialization) (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (hRS : alg_size_bound_of_polynomial_root G)
    (h_loc_4848 : local_valuation_property G) (h_mem_603 : normalized_homogeneous_specialization G)
    (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k) (hS : S.homogeneous_chart_data g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) (h_loc_8499 : S.binary_witt_polynomials Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.FieldPointCoordinateData g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded_1 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.FieldValuedPoint S.E) (distinguished_filtration : Fin (S.r + 1) → S.E), s.BaseChangeCompatibility distinguished_filtration →
        (∀ l, Exceptional_1 (G^[4] g) fun _ : Unit => distinguished_filtration l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ s)).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0) →
        ∃ A : Finset (S.G.FieldValuedPoint Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.FieldValuedPoint C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.projective_chart_condition_1 o' y ∧ a'.BaseChangeCompatibility y ∧
              ∀ l, Alg_102 (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.point_derivation_coordinate D a b = ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ s)).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.BaseChangeCompatibility x ∧ IntegralAt_1 S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, h_mem_412, h_mem_15⟩ := h_loc_4848 S g θ hS Ω C P o ξ Γ
  have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, exists_bounded_automorphy_factor_1⟩ :=
    h_mem_603 S (G g) θ (homogeneous_chart_data_mono h_le_7478 hS) K₀ Z h_loc_18639 ζ T₀ (point_bound_of_coordinate_condition h_le_7478 int_109) h_loc_8499 Ω δ o' b T h_mem_15
  have h_le_389 : ∀ l, height_polynomial_bound (G^[2] g) (R l) := fun l => (hR l).1
  have h_loc_21209 : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, bounded_prod_leading_coeff hG h_loc_21209 R h_le_389, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s distinguished_filtration hs uniform_points_of_torsion_orbit_sum trace_bound_of_entry_bounds
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.FieldValuedPoint Ω := fun τ => P - S.const Ω (S.arithmeticAction_1 τ s) with hX
  set EvenHeightInequalities : (S.E ≃ₐ[S.k] S.E) → Set (S.G.FieldValuedPoint Ω) := fun τ =>
    {a | κ.Specialises_1 S.E a ∧ δ.Specialises_1 S.E (X τ - a) ∧ ∃ y, a.BaseChangeCompatibility y ∧ y h_loc_18639 = 1}
  set ArithmeticProjectorData : Set (S.G.FieldValuedPoint Ω) := {a | ∃ τ y, a.BaseChangeCompatibility y ∧ y h_loc_18639 = 1 ∧ ∀ x, (X τ).BaseChangeCompatibility x → x h_loc_18639 = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.FieldValuedPoint Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ EvenHeightInequalities τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have h_subset_56 : ∀ τ, EvenHeightInequalities τ ⊆ ArithmeticProjectorData := by
    rintro τ a ⟨h_loc_9485, h_ne_zero_1125, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (exists_bounded_automorphy_factor_1 Ω (X τ) x hx hxo).1 a y h_loc_9485 h_ne_zero_1125 hay hyo l⟩
  have h_loc_10955 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ ArithmeticProjectorData,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ ArithmeticProjectorData := by
    rintro σ hσ a ⟨τ, y, hay, hyo, scaled_root_bound⟩
    have h_loc_1710 := point_action_of_fixing_coordinates Γ.is_unit_of_invertible_change σ hσ s
    have h_loc_4017 : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => map_symm_map_point σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.base_change_compatibility_map S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).BaseChangeCompatibility fun l => σ.symm (x l) := by
      rw [← h_loc_4017 τ, h_loc_1710 τ]
      exact S.G.base_change_compatibility_map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (scaled_root_bound _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have h_subset_120 : A' ⊆ ArithmeticProjectorData := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact h_loc_10955 σ hσ a₀ (h_subset_56 τ ha₀)
  obtain ⟨h_arg_5945, h_arg_14584⟩ : ArithmeticProjectorData.Finite ∧ ArithmeticProjectorData.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := torsion_orbit_filtration_condition P hs uniform_points_of_torsion_orbit_sum h_loc_18639 R (fun l => (h_le_389 l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := trace_bound_of_entry_bounds τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.FieldValuedPoint Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.BaseChangeCompatibility y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ ArithmeticProjectorData, a.BaseChangeCompatibility (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, scaled_root_bound⟩
      have h : ∃ y, a.BaseChangeCompatibility y ∧ y ∈ U := ⟨y, hay, hU τ y scaled_root_bound⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f ArithmeticProjectorData U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f ArithmeticProjectorData := fun a ha a' ha' e =>
      HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (iterate_product_le_iterate hG h_loc_21209)
  have h_finite_121 : A'.Finite := h_arg_5945.subset h_subset_120
  have h_loc_25097 : (EvenHeightInequalities 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := trace_bound_of_entry_bounds 1
    obtain ⟨a, y, h_loc_9485, h_ne_zero_1125, hay, hyo⟩ := (exists_bounded_automorphy_factor_1 Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, h_loc_9485, h_ne_zero_1125, y, hay, hyo⟩
  have h_finite_94 : ∀ τ, (EvenHeightInequalities τ).Finite := fun τ => h_arg_5945.subset (h_subset_56 τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have h_loc_802 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) δ := by
    have h1 := (S.point_condition_iff_specialises δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have h_mem_2050 : ∀ h ∈ H, h ∈ S.point_subgroup δ := fun h hh => (S.mem_point_subgroup_iff δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ EvenHeightInequalities τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ EvenHeightInequalities τ := by
    rintro τ φ a ⟨h_loc_9485, h_ne_zero_1125, y, hay, hyo⟩
    set h_loc_4121 : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with h_loc_18430
    refine ⟨h_loc_9485.trans (HomogeneousCoefficientSystem.FieldValuedPoint.point_specialization_of_base_change (AlgHom.id S.E Ω) Function.injective_id h_loc_4121 a.1.rep
      (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a) (S.G.base_change_compatibility_map S.homogeneous (h_loc_4121.restrictScalars S.k) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a))),
      ?_, fun l => φ (y l), S.G.base_change_compatibility_map S.homogeneous (h_loc_4121.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (X τ - a) := by
      have h1 := (S.point_condition_iff_specialises δ _).2 h_ne_zero_1125
      rwa [hH] at h1
    have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition (S.point_subgroup δ) (X τ - a - δ) := by
      intro q e hq h_mem_816
      exact ScalarTowerExtensions.subgroup_point_specialization S H hε h_loc_802 q e hq fun p hp => h_mem_816 p (h_mem_2050 p hp)
    have key := theta_embedding_of_point_specialization.realises_sum_of_mapped_points S δ (X τ - a - δ) nonvanishing_on_closed_ball_of_frequently (AlgHom.id S.E Ω) h_loc_4121
    have local_valuation_transfer_of_variable_family : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep δ)) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep δ)
    have h_loc_11095 : S.G.map S.homogeneous (h_loc_4121.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (h_loc_4121.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.ring_map_comp_compatible S.homogeneous, e]
    have h_loc_21063 : S.G.map S.homogeneous (h_loc_4121.restrictScalars S.k) (S.const Ω (S.arithmeticAction_1 τ s)) =
        S.const Ω (S.arithmeticAction_1 τ s) := by
      change S.G.map S.homogeneous (h_loc_4121.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (h_loc_4121.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => h_loc_4121.commutes e
      rw [S.G.ring_map_comp_compatible S.homogeneous, e]
    rw [local_valuation_transfer_of_variable_family, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, h_loc_21063, hPQ, map_add, h_loc_11095]
    abel
  have over_object : ∀ τ, ∀ a ∈ EvenHeightInequalities τ, ∃ (a' : S.G.FieldValuedPoint C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.projective_chart_condition_1 h_loc_18639 y ∧ a'.BaseChangeCompatibility y ∧
        ∀ l, Alg_102 (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨h_loc_9485, h_ne_zero_1125, y, hay, hyo⟩ := ha
    let c : S.G.FieldValuedPoint Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.BaseChangeCompatibility y' ∧ y' h_loc_18639 = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.BaseChangeCompatibility y' → y' h_loc_18639 = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.BaseChangeCompatibility y' ∧ y' h_loc_18639 = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact eq_of_base_change_compatibility (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have h_loc_14410 : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine finite_orbit_algebraicity Γ.u Γ.closure (y l) (((h_finite_94 τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨h_loc_9485, h_ne_zero_1125, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.base_change_compatibility_map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using h_loc_14410
    have hι := (algebraMap C Ω).injective
    have h_loc_7969 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have h_loc_21090 : S.ω.projective_chart_condition_1 h_loc_18639 y' := ⟨int_109.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← intermediate_field_condition_108.aeval_alg_hom_apply]
      simp only [h_loc_7969]
      exact hay.polynomial_window_estimate S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.FieldValuedPoint C, a'.BaseChangeCompatibility y' :=
      HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_21090.2.2 ⟨h_loc_18639, int_109.1.1, by rw [h_loc_21090.2.1]; exact one_ne_zero⟩
    have is_unit_of_matrix_base_change : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').BaseChangeCompatibility y := by
      have h1 := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [h_loc_7969] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := trace_bound_of_entry_bounds τ
    have h_loc_12128 : (S.arithmeticAction_1 τ s).BaseChangeCompatibility fun l => τ (distinguished_filtration l) := S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext hay is_unit_of_matrix_base_change, h_loc_21090, ha', fun l => ?_⟩
    have h := polynomial_root_size_bound hG hT hRS hS Γ h_loc_12128 (fun l => exceptional_algebra_map τ (uniform_points_of_torsion_orbit_sum l)) hx hxo (R l) (h_le_389 l)
      (hlc x hq l) ((exists_bounded_automorphy_factor_1 Ω (X τ) x hx hxo).1 a y h_loc_9485 h_ne_zero_1125 hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (alg_101 h).mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have h_mem_311 : ∀ τ, ∀ a ∈ EvenHeightInequalities τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.point_derivation_coordinate D a b = ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b := by
    rintro τ a ⟨-, h_ne_zero_1125, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.point_derivation_coordinate D (X τ - a) b = 0 :=
      subgroup_of_witt_coordinates hAC hH h_mem_412 h_ne_zero_1125 (Γ.lam i) (fun v wed_100 => (Γ.constant v).2 wed_100 i) D
    have e : a = P - S.const Ω (S.arithmeticAction_1 τ s) - (X τ - a) := by simp [hX]
    rw [e, point_derivation_coordinate_sub, point_derivation_coordinate_sub, point_derivation_coordinate_const]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have h_loc_5755 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.FieldValuedPoint C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.projective_chart_condition_1 o' y → a'.BaseChangeCompatibility y → (∀ l, Alg_102 (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.FieldValuedPoint C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.projective_chart_condition_1 o' y' ∧ a''.BaseChangeCompatibility y' ∧
          ∀ l, Alg_102 (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy h_arg_8162 uniform_points_of_torsion_orbit_sum
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          map_polynomial_substitution]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have h_loc_14410 : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using h_loc_14410
    have hι := (algebraMap C Ω).injective
    have h_loc_20426 : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have bounded_integral_weighted_coeff : S.ω.projective_chart_condition_1 o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← intermediate_field_condition_108.aeval_alg_hom_apply]
      simp only [h_loc_20426]
      rw [intermediate_field_condition_108.aeval_alg_hom_apply, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.FieldValuedPoint C, a''.BaseChangeCompatibility z :=
      HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous bounded_integral_weighted_coeff.2.2 ⟨o', bounded_integral_weighted_coeff.1, by rw [bounded_integral_weighted_coeff.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, bounded_integral_weighted_coeff, ha'', fun l => hom_eq_of_fixing_generators (σ : Ω →+* Ω) (uniform_points_of_torsion_orbit_sum l) (hz l) hu⟩
    refine HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (S.G.base_change_compatibility_map S.homogeneous _ h_arg_8162)) ?_
    have h1 := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [h_loc_20426] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ ArithmeticProjectorData, ∃ x, a.BaseChangeCompatibility x ∧ IntegralAt_1 S.ω.Λ O x := by
    rintro O - h_arg_8893 a ⟨τ, y, hay, hyo, scaled_root_bound⟩
    obtain ⟨x, hx, hxo, tan_101, h_loc_13692, h_mem_2459⟩ := h_arg_8893 τ
    have h_mem_1318 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (h_loc_13692 i)
    have eva_108 : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x tan_101
    have h_mem_2145 : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => eva_108 j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ h_mem_2459 (O.toSubring.prod_mem fun j _ => h_mem_1318 _)
    have h_mem_1530 : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (eva_108 l)
      refine root_mem_of_unit_leading_coeff O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact h_mem_2145 l)
        (by rw [hlm]; exact eva_108 l) ?_
      · rw [Polynomial.coeff_map]
        exact h_mem_1318 _
      · rw [Polynomial.eval_map]
        exact scaled_root_bound x hx hxo l
    exact ⟨y, hay, h_loc_18639, int_109.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact h_mem_1530 l⟩
  have hrefl : ∀ a : S.G.FieldValuedPoint Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a))
      (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep a)
  refine ⟨h_finite_121.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h_loc_25097
    exact ⟨a, h_finite_121.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' h_finite_121]
    exact (Set.ncard_le_ncard h_subset_120 h_arg_5945).trans h_arg_14584
  · intro σ hσ a ha
    rw [h_finite_121.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.ring_map_comp_compatible S.homogeneous]
    rfl
  · intro a ha
    rw [h_finite_121.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, h_arg_8162, uniform_points_of_torsion_orbit_sum⟩ := over_object τ a₀ ha₀
    obtain ⟨a'', y', e, hy', h_arg_5991, h_exists_207⟩ := h_loc_5755 σ hσ a' h_loc_18639 y hy h_arg_8162 uniform_points_of_torsion_orbit_sum
    exact ⟨a'', h_loc_18639, y', e, hy', h_arg_5991, h_exists_207⟩
  · intro a ha D i
    rw [h_finite_121.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact point_coordinate_extension_1 Γ σ hσ a₀ (h_mem_311 τ a₀ ha₀) D i
  · intro O hO h_arg_8893 a ha
    exact hint O hO h_arg_8893 a (h_subset_120 (h_finite_121.mem_toFinset.1 ha))

end valued_point_condition

end Corollaries_1.LogCotangent_1
