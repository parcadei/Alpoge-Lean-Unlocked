module
public import P.SpecializationOfPointCondition_M84201
public import P.HomogeneousEvalOfCompatiblePoints_M21337
public import P.ExistsCountableCompatibleExtension_M38419

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_hypothesis_2
open MvPolynomial HomogeneousCoefficientSystem
variable (S : SmoothHomogeneousPresentation)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem homogeneous_eval_of_compatible_points {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.FieldValuedPoint M}
    {x y : Fin (S.r + 1) → M} (hx : P.BaseChangeCompatibility x) (hy : P.BaseChangeCompatibility y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem projective_specialization_relation {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.FieldValuedPoint K × S.G.FieldValuedPoint L)}
    (blo_104 : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.BaseChangeCompatibility (fun l => i (z l)) ∧ p.BaseChangeCompatibility fun l => φ (z l))
    {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.BaseChangeCompatibility fun l => i (x l)) : p.BaseChangeCompatibility fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (blo_104 P p).1 h
  obtain ⟨u, -, hz⟩ := hP.exists_nonzero_smul_of_common_image hPz
  have h_ne_208 : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have h_loc_214 : p.BaseChangeCompatibility (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [h_ne_208 l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨eva_108, -⟩ := h_loc_214
    exact eva_108 (by rw [h0, zero_smul])
  have := h_loc_214.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem exists_compatible_field_point {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.projective_chart_condition_1 o fun l => i (x l)) : ∃ p : S.G.FieldValuedPoint L, p.BaseChangeCompatibility fun l => φ (x l) := by
  refine FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [intermediate_field_condition_108.aeval_alg_hom_apply] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := intermediate_field_condition_108.aeval_alg_hom_apply φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem fg_adjoin_finset_1 {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem exists_character_of_finitely_generated (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, eq_zero_of_rat_mul_integral, ring_hom_ext_of_surjective_mod⟩ := variety_base_change_add_hom S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := ring_hom_ext_of_surjective_mod S.E (RingHom.id S.E) eq_zero_of_rat_mul_integral
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem specialises_to_multiple {Z : S.G.FieldValuedPoint K} {H₀ : AddSubgroup (S.G.FieldValuedPoint S.E)} (int_109 : S.binary_witt_polynomials Z = H₀)
    (m : ℕ) : Z.Specialises_1 S.E (m • Z) := by
  have h1 : S.point_specialization_condition (S.binary_witt_polynomials Z) Z := (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S Z Z).2 fun _ _ _ h => h
  have h2 := nonzero_scale_reduction.specialization_zsmul S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S Z (m • Z)).1 fun q e hq h_mem_816 => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply h_mem_816
  rw [int_109] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem specialises_of_nonzero_multiple {Z : S.G.FieldValuedPoint K} (int_109 : S.projective_polynomial_condition Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.Specialises_1 S.E (m • Z)) : (m • Z).Specialises_1 S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous Z
  have hyo : y o ≠ 0 := h.local_factor_congruence hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.BaseChangeCompatibility ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have h_loc_23709 : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have h_loc_14106 : S.ω.projective_chart_condition_1 o ((y o)⁻¹ • y) := ⟨ho.1, h_loc_23709, fun i => hξ.polynomial_window_estimate S.homogeneous i⟩
  have htop := SmoothHomogeneousPresentation.IntermediateNumberFields.projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders S int_109 hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have h_loc_21805 : ∀ a, S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have commuting_matrix_polynomial_relation := S.spanning K o _ h_loc_14106 (D₁.restrictScalars S.k) fun a => by
      rw [← HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ hξ h_loc_14106]
      exact h_loc_21805 a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact commuting_matrix_polynomial_relation l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => IntegralExtensions_2.is_algebraic_of_derivations_zero (E := K') fun D => hD D t⟩
  have trace_bound_of_entry_bounds : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.normalized_coordinate_transcendence_bound hξ hx h_loc_23709 ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, trace_bound_of_entry_bounds]

private theorem exists_auxiliary_of_orbit_approximation {Z : S.G.FieldValuedPoint K} {m : ℕ} (h : (m • Z).Specialises_1 S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.binary_witt_polynomials (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.binary_witt_polynomials Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).BaseChangeCompatibility y' := (FieldValuedPoint.base_change_compatible_rep _).smul (inv_ne_zero hwo)
  have h_loc_16940 : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (fg_adjoin_finset_1 S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, eq_zero_of_rat_mul_integral, ring_hom_ext_of_surjective_mod⟩ := variety_base_change_add_hom R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨h_loc_15689, h_loc_577, exi_115⟩ := exists_homogenization_of_total_degree_le F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul h_loc_577
  refine ⟨X o * h_loc_15689, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => eq_zero_of_rat_mul_integral (Subtype.ext h0)
    rw [Ne, homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) hy' hG, map_mul, aeval_X, h_loc_16940, one_mul, exi_115 K y' h_loc_16940, hF]
    exact hf
  intro p hp hlo_121
  have hpo : p.1.rep o ≠ 0 := fun h0 => hlo_121 (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.BaseChangeCompatibility x := (FieldValuedPoint.base_change_compatible_rep p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) y' x
    ((FieldValuedPoint.specialises_iff_vanishing hy' hx h_loc_16940 hxo).1 hp)
  have h_loc_4991 : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have h_ne_zero_347 : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, h_loc_4991, ← exi_115 S.E x hxo]
    intro h0
    apply hlo_121
    rw [homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := ring_hom_ext_of_surjective_mod S.E φ.toRingHom h_ne_zero_347
  have h_loc_13371 : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := h_loc_13371 (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let sign_order_of_weights_3 : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let h_loc_18981 : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, blo_104, -⟩ := SmoothHomogeneousPresentation.IntermediateNumberFields.exists_joint_measure_of_steps S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := exists_compatible_field_point S T.val Subtype.val_injective χ (x := sign_order_of_weights_3) ho
  have h_loc_19782 : (Z, v') ∈ J := (blo_104 Z v').2 ⟨sign_order_of_weights_3, hy, hv'⟩
  have h_loc_10918 : (m • Z, m • v') ∈ J := J.nsmul_mem h_loc_19782 m
  have h_cont_63 := projective_specialization_relation S T.val Subtype.val_injective χ blo_104 h_loc_10918 (x := fun l => algebraMap R T (h_loc_18981 l))
    (o := o) (Subtype.ext h_loc_16940) hy'
  have h_loc_18213 : (fun l => χ (algebraMap R T (h_loc_18981 l))) = x := funext fun l => (h_loc_13371 _).trans (hφ l)
  rw [h_loc_18213] at h_cont_63
  exact ⟨v', FieldValuedPoint.point_specialization_of_base_change T.val Subtype.val_injective χ sign_order_of_weights_3 hy hv', FieldValuedPoint.BaseChangeCompatibility.ext h_cont_63 hx⟩

private theorem specialisation_of_nonvanishing {W : S.G.FieldValuedPoint K} {H₀ : AddSubgroup (S.G.FieldValuedPoint S.E)} (hW : S.binary_witt_polynomials W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (h_loc_8218 : aeval W.1.rep G ≠ 0)
    {v : S.G.FieldValuedPoint S.E} (wed_100 : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have is_unit_of_matrix_base_change : ∀ t : S.G.FieldValuedPoint S.E, S.const S.E t = t := fun t => S.G.map_point_self S.homogeneous t
  have hsub : S.binary_witt_polynomials W ⊆ S.binary_witt_polynomials (W + S.const K v) := by
    intro p hp
    have h_loc_17970 : p - v ∈ S.binary_witt_polynomials W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp wed_100
    have := SmoothHomogeneousPresentation.IntermediateNumberFields.specialises_add_const S h_loc_17970 v
    rwa [is_unit_of_matrix_base_change, sub_add_cancel] at this
  have h_loc_15301 : (W + S.const K v).Specialises_1 S.E W :=
    (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S _ W).1 fun q e hq h0 =>
      (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have h_ne_zero_61 : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => h_loc_8218 (h_loc_15301 G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := exists_character_of_finitely_generated S T (fg_adjoin_finset_1 S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let h_loc_22979 : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let h_loc_3207 : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let h_loc_19458 : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval h_loc_22979 G : T) : K) = aeval w G := (intermediate_field_condition_108.aeval_alg_hom_apply T.val h_loc_22979 G).symm
  have e2 : ((aeval h_loc_3207 G : T) : K) = aeval w' G := (intermediate_field_condition_108.aeval_alg_hom_apply T.val h_loc_3207 G).symm
  have hunit : aeval h_loc_22979 G * aeval h_loc_3207 G * h_loc_19458 = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval h_loc_22979 G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have nor_101 : χ (aeval h_loc_3207 G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, blo_104, hc⟩ := SmoothHomogeneousPresentation.IntermediateNumberFields.exists_joint_measure_of_steps S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := exists_compatible_field_point S T.val Subtype.val_injective χ (x := h_loc_22979) ho
  have h_le_4685 : (W, u) ∈ J := (blo_104 W u).2 ⟨h_loc_22979, hw, hu⟩
  have h_mem_2105 : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem h_le_4685 (hc v)
    rwa [Prod.mk_add_mk, is_unit_of_matrix_base_change] at this
  have huv := projective_specialization_relation S T.val Subtype.val_injective χ blo_104 h_mem_2105 (x := h_loc_3207) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.binary_witt_polynomials W := FieldValuedPoint.point_specialization_of_base_change T.val Subtype.val_injective χ h_loc_22979 hw hu
    rwa [hW] at hu'
  · rw [Ne, homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep u) hu hG, intermediate_field_condition_108.aeval_alg_hom_apply]
    exact hc1
  · rw [Ne, homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep _) huv hG, intermediate_field_condition_108.aeval_alg_hom_apply]
    exact nor_101

end

theorem projective_degree_base_change (H : AddSubgroup (S.G.FieldValuedPoint S.E))
    (hH : ∀ p : S.G.FieldValuedPoint S.E, S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) p → p ∈ H) {d : ℕ}
    (hd : point_degree_condition S (H : Set (S.G.FieldValuedPoint S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.FieldValuedPoint K}
    (int_109 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.BaseChangeCompatibility y) (hb : S.ω.projective_chart_condition_1 b y) (h_loc_13288 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.FieldValuedPoint S.E)) (h_loc_107 : S.binary_witt_polynomials Z = H₀) : add_subgroup_condition H₀ := by
  intro m hm v wed_100
  obtain ⟨K₀, Z₀, hgen, is_unit_of_matrix_base_change⟩ := SmoothHomogeneousPresentation.IntermediateNumberFields.exists_field_of_definition S Z
  have hloc : S.binary_witt_polynomials Z₀ = H₀ := by rw [← h_loc_107, ← is_unit_of_matrix_base_change, SmoothHomogeneousPresentation.IntermediateNumberFields.witt_polynomials_map_invariant]
  have h1 := specialises_to_multiple S hloc m
  have h2 := specialises_of_nonzero_multiple S hgen hm h1
  have h_loc_25119 : S.binary_witt_polynomials (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, h_loc_8218, ring_hom_ext_of_surjective_mod⟩ := exists_auxiliary_of_orbit_approximation S h2
  obtain ⟨u, hu, h_loc_17460, h_arg_3085⟩ := specialisation_of_nonvanishing S h_loc_25119 hG h_loc_8218 wed_100
  obtain ⟨a, ha, hau⟩ := ring_hom_ext_of_surjective_mod u (h_loc_25119 ▸ hu) h_loc_17460
  obtain ⟨c, hc, hcu⟩ := ring_hom_ext_of_surjective_mod (u + v) (h_loc_25119 ▸ H₀.add_mem hu wed_100) h_arg_3085
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end Corollaries_1.LogCotangent_1.number_field_valuation_hypothesis_2
