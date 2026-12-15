import P.DerivativeValuationLowerBound_M98045
import P.CoefficientsVanishOfDistinctPoleOrders_M34322
import P.WeightSingle_M06580

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra

open w_arith.IntermediateFieldIndependence_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

noncomputable def lift (hP : binary_polynomial_value_condition) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem lift_compatible_and_apply (hP : binary_polynomial_value_condition) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    CompatibleReductionLift p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem lift_unique_2 (hP : binary_polynomial_value_condition) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : CompatibleReductionLift d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (lift_compatible_and_apply hP X (d, a X.x))

noncomputable def extend_derivation_2 (hP : binary_polynomial_value_condition) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (lift_compatible_and_apply hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (lift_compatible_and_apply hP X p).1 z, (lift_compatible_and_apply hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (lift_compatible_and_apply hP X p).2, (lift_compatible_and_apply hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (lift_compatible_and_apply hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (lift_compatible_and_apply hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (lift_compatible_and_apply hP X p).2]

def bounded_derivations (hL : Bou_101) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : Place_1 Ω F, Q.finrank_le_sum_local_contributions 0 (a Q.exists_bounded_homogeneous_reduction)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.to_add_valuation_1 Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.local_contribution_bound_zero 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (Q.constant_regular_at_place hL.field_algebra_condition c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def encard_bounded_polynomial_pairs_le (hL : Bou_101) (hP : binary_polynomial_value_condition) (X : Frame Ω F) :
    Submodule Ω (complex_constant_derivations Ω × F) :=
  (bounded_derivations hL).comap ((extend_derivation_2 hP X).comp ((complex_constant_derivations Ω).subtype.prodMap LinearMap.id))

theorem lift_mem_iff_polynomial_bound (hL : Bou_101) (hP : binary_polynomial_value_condition) (X : Frame Ω F) (p : complex_constant_derivations Ω × F) :
    p ∈ encard_bounded_polynomial_pairs_le hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ bounded_derivations (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem lift_mem_of_negative_frame_section (hL : Bou_101) (hP : binary_polynomial_value_condition) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ bounded_derivations (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with h_arg_13085
  have he : CompatibleReductionLift (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := lift_unique_2 hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.rec_101 hL.algebraic_extension_condition_3
  obtain ⟨-, hK⟩ := X.canonical_order_of_uniformizer hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 hL.field_extension_condition_11 Q hz
  have h_mem_1557 := (hL.algebraic_extension_condition_1 Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at h_mem_1557
  have h2 := Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 h_mem_1557 (Or.inr le_rfl : Q.finrank_le_sum_local_contributions (Q.valuation_pow_degree_le_of_total_degree_le (X.D Q.exists_bounded_homogeneous_reduction)) (X.D Q.exists_bounded_homogeneous_reduction))
  simpa [e] using h2

theorem derivation_kernel_of_compatible_lifts (hL : Bou_101) (hP : binary_polynomial_value_condition) (X : Frame Ω F)
    [Module.Finite Ω (complex_constant_derivations Ω)] [Module.Finite Ω (encard_bounded_polynomial_pairs_le hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, CompatibleReductionLift d a ∧ ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (complex_constant_derivations Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (encard_bounded_polynomial_pairs_le hL hP X) := by
  set fs : encard_bounded_polynomial_pairs_le hL hP X →ₗ[Ω] complex_constant_derivations Ω :=
    (LinearMap.fst Ω (complex_constant_derivations Ω) F).comp (encard_bounded_polynomial_pairs_le hL hP X).subtype with pairing_sub_left
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (complex_constant_derivations Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [lift_mem_iff_polynomial_bound, ← lift_unique_2 hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] encard_bounded_polynomial_pairs_le hL hP X :=
    ((LinearMap.inr Ω (complex_constant_derivations Ω) F).comp (X.R (-1) 0).subtype).codRestrict (encard_bounded_polynomial_pairs_le hL hP X)
      (fun f => lift_mem_of_negative_frame_section hL hP X f.2) with hj
  have h_inj_42 : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : encard_bounded_polynomial_pairs_le hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj h_inj_42] at h4
  omega

theorem quadratic_presentation_frame_estimate (hL : Bou_101) (hP : binary_polynomial_value_condition) (hD : ideal_bound_condition_2) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : Place_1 Ω F} (hX : X.x = x)
    (mat_106 : QuadraticAlgebraPresentation F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * prime_matrix_condition_of_siegel_geometry Ω F ≤ m) (hgn : 2 * prime_matrix_condition_of_siegel_geometry Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' rank_preserving_evaluation_bound m n)) Ω) :
    Module.Finite Ω (encard_bounded_polynomial_pairs_le hL hP X) ∧
      Module.finrank Ω (encard_bounded_polynomial_pairs_le hL hP X) + 2 * prime_matrix_condition_of_siegel_geometry Ω F ≤ m + n + 3 := by
  have hxm := mat_106.pole.1
  have h_loc_7254 := mat_106.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuation_eq_exp_neg_order] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuation_eq_exp_neg_order] at h_loc_7254; omega
  have log_height_nat_cast_le_finrank_mul : ∀ (Q : Place_1 Ω F) (k : ℕ), Q.finrank_le_sum_local_contributions 0 (k : F) := fun Q k => by
    simpa using Q.constant_regular_at_place hL.field_algebra_condition (k : Ω)
  set L1 := galois_double_theta_translate Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with coefficient_norm_4
  set L2 := galois_double_theta_translate Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set period_coordinate_list := galois_double_theta_translate Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with period_coordinates_2
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), CompatibleReductionLift d a → a ∈ bounded_derivations (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ period_coordinate_list := by
    intro d a hl hreg
    refine ⟨(hL.algebraic_extension_condition_1 Ω F _ _).mpr fun Q => ?_, (hL.algebraic_extension_condition_1 Ω F _ _).mpr fun Q => ?_,
      (hL.algebraic_extension_condition_1 Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.place_order_antitone (by push_cast; omega) (derivative_valuation_lower_bound hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact compatible_derivation_preserves_regularity hL hl Q (hreg Q) (mat_106.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.place_order_antitone (by push_cast; omega) (derivative_valuation_lower_bound hL hl Q (hreg Q) hy0 h_loc_7254)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact compatible_derivation_preserves_regularity hL hl Q (hreg Q) (mat_106.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.place_order_antitone (by push_cast; omega) (compatible_derivation_pole_order_bound hL hl Q (hreg Q) hx0 hy0 hxm h_loc_7254)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (mat_106.reg Q hQ).1
      have h_loc_22216 := (mat_106.reg Q hQ).2
      have h1 := Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (log_height_nat_cast_le_finrank_mul Q n) h_loc_22216)
        (compatible_derivation_preserves_regularity hL hl Q (hreg Q) hxQ)
      have h2 := Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (Q.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (log_height_nat_cast_le_finrank_mul Q m) hxQ)
        (compatible_derivation_preserves_regularity hL hl Q (hreg Q) h_loc_22216)
      simp only [add_zero] at h1 h2
      exact Q.local_bound_sub hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 h1 h2
  let h_loc_12562 : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let h_ne_zero_388 : encard_bounded_polynomial_pairs_le hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (complex_constant_derivations Ω) F).comp (encard_bounded_polynomial_pairs_le hL hP X).subtype)
      (h_loc_12562.comp ((extend_derivation_2 hP X).comp (((complex_constant_derivations Ω).subtype.prodMap LinearMap.id).comp
        (encard_bounded_polynomial_pairs_le hL hP X).subtype)))
  have h_loc_9102 : ∀ p : encard_bounded_polynomial_pairs_le hL hP X, h_ne_zero_388 p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : encard_bounded_polynomial_pairs_le hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (lift_compatible_and_apply hP X _).2
  have combine_arithmetic_bounds : ∀ p : encard_bounded_polynomial_pairs_le hL hP X, h_ne_zero_388 p ∈ L1.prod L2 := by
    intro p
    rw [h_loc_9102, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (lift_compatible_and_apply hP X _).1 ((lift_mem_iff_polynomial_bound hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := h_ne_zero_388.codRestrict (L1.prod L2) combine_arithmetic_bounds
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : h_ne_zero_388 p = 0 := congrArg Subtype.val hp
    rw [h_loc_9102, Prod.mk_eq_zero] at hp'
    obtain ⟨eq_zero_of_rat_mul_integral, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans eq_zero_of_rat_mul_integral
    have hsum := differentiated_monomial_relation (lift_compatible_and_apply hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 mat_106.eq hax hay
    have hc := coefficients_vanish_of_distinct_pole_orders hL P hx0 hy0 hmn hxm h_loc_7254 _ hsum
    have has_matrix_derivative_at_ratio := derivation_eq_zero_of_vanish_on_generators hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext has_matrix_derivative_at_ratio) eq_zero_of_rat_mul_integral)
  have h_loc_4573 : Module.Finite Ω L1 := hL.field_algebra_condition_18 Ω F _
  have h_loc_16987 : Module.Finite Ω L2 := hL.field_algebra_condition_18 Ω F _
  have h_finite_82 : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have h_finite_8 : Module.Finite Ω (encard_bounded_polynomial_pairs_le hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨h_finite_8, ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_of_prescribed_valuation hL P (N := m) (by omega)
  have eva_108 : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have h_loc_15599 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := h_loc_15599
    have hp' : h_ne_zero_388 p = (u, 0) := congrArg Subtype.val hp
    rw [h_loc_9102, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (lift_compatible_and_apply hP X _).1 ((lift_mem_iff_polynomial_bound hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have h_loc_11575 := (hL.algebraic_extension_condition_1 Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at h_loc_11575
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have polynomial_bound_of_arithmetic_point : P.valuation_pow_degree_le_of_total_degree_le u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : IsCurveFunctionField Ω F).field_identity_eq
    have form_nonneg_of_mem : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have height_bound_prod : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [height_bound_prod] at h_loc_11575
    rcases h_loc_11575 with h | h
    · rw [← height_bound_prod] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr form_nonneg_of_mem] at h
    · rw [P.valuation_mul_constant hL.intermediate_field_polynomial_condition_holds_6 hL.field_algebra_condition form_nonneg_of_mem, hL.intermediate_field_polynomial_condition_holds_6 Ω F P y u hy0 hu0, h_loc_7254] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt eva_108
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - prime_matrix_condition_of_siegel_geometry Ω F :=
    finrank_single_divisor_eq hL P (by push_cast; omega)
  have rea_104 : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - prime_matrix_condition_of_siegel_geometry Ω F :=
    finrank_single_divisor_eq hL P (by push_cast; omega)
  omega

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.SubfieldAlgebra
