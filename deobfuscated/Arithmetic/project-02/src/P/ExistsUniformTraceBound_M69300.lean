import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.ResidueDerivationData

open Module w_arith.IntermediateFieldIndependence_2
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem finite_places_failing_local_contribution_bound (hC : Bou_101) (f : F) : {P : Place_1 Ω F | ¬P.finrank_le_sum_local_contributions 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, Place_1.finrank_le_sum_local_contributions]
  · exact (hC.algebraic_relation Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [IsCurveFunctionField Ω F] in
theorem frame_ne_scalar (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem uniformizer_expansion_eq_zero (hC : Bou_101) (P : Place_1 Ω F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.exists_nonzero_coeff_expansion z i 1 = 0 := by
  have h := (hC.finite_field_data_2 Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.local_contribution_bound_zero 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem order_sub_residue_eq_one (hC : Bou_101) (X : Frame Ω F) (P : Place_1 Ω F) (hx : P.finrank_le_sum_local_contributions 0 X.x) (hK : X.K P = 0) :
    P.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have h_loc_8439 : z' ≠ 0 := sub_ne_zero.2 (frame_ne_scalar X _)
  have h1 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le z' := (P.vanishing_order_sub_value hC hx).resolve_left h_loc_8439
  by_contra eva_108
  have hz : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := P.rec_101 hC.algebraic_extension_condition_3
  obtain ⟨h_le_7612, h_loc_21352⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  have hDz : P.valuation_pow_degree_le_of_total_degree_le (X.D P.exists_bounded_homogeneous_reduction) = 0 := by omega
  obtain ⟨-, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := hC.field_finset_condition Ω F P P.exists_bounded_homogeneous_reduction (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := parabolic_lie_automorphism_exp_of_nilpotent_ad z' (P.valuation_pow_degree_le_of_total_degree_le z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, uniformizer_expansion_eq_zero hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.valuation_pow_degree_le_of_total_degree_le z' - 1 + 1 - P.valuation_pow_degree_le_of_total_degree_le z') = {0} := by
    rw [show P.valuation_pow_degree_le_of_total_degree_le z' - 1 + 1 - P.valuation_pow_degree_le_of_total_degree_le z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.field_algebra_condition_21 Ω F P P.exists_bounded_homogeneous_reduction (X.D P.exists_bounded_homogeneous_reduction) hz h_le_7612).2
  have c2 := (hC.field_algebra_condition_21 Ω F P P.exists_bounded_homogeneous_reduction z' hz h_loc_8439).2
  rw [hDz] at c1
  have curve_point_vanishing_of_fiber_hypotheses : ((P.valuation_pow_degree_le_of_total_degree_le z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := IsCurveFunctionField.field_identity_eq (k := Ω) (F := F)
    rw [show P.valuation_pow_degree_le_of_total_degree_le z' - 1 - 0 + 1 = P.valuation_pow_degree_le_of_total_degree_le z' by ring]
    exact_mod_cast (show P.valuation_pow_degree_le_of_total_degree_le z' ≠ 0 by omega)
  rw [show P.valuation_pow_degree_le_of_total_degree_le z' - 1 - 0 + 1 = P.valuation_pow_degree_le_of_total_degree_le z' by ring] at e curve_point_vanishing_of_fiber_hypotheses
  exact mul_ne_zero (mul_ne_zero c1 curve_point_vanishing_of_fiber_hypotheses) c2 e.symm

theorem coordinate_dichotomy_1 (hC : Bou_101) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : CompatibleReductionLift d a) : ∃ B : Finset (Place_1 Ω F), ∀ P, P ∉ B → P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction) := by
  refine ⟨(finite_places_failing_local_contribution_bound hC X.x).toFinset ∪ (finite_places_failing_local_contribution_bound hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := order_sub_residue_eq_one hC X P hx hK
  obtain ⟨h_le_267, -⟩ := hC.field_finset_condition Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.field_algebra_condition_4]
    exact P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hax (P.constant_regular_at_place hC.field_algebra_condition _)
  have to_homogeneous_elimination_data : P.exists_bounded_homogeneous_reduction ∈ P.R :=
    (hC.field_algebra_condition_4 Ω F P _).2 (Or.inr (by rw [P.rec_101 hC.algebraic_extension_condition_3]; omega))
  exact (hC.field_algebra_condition_4 Ω F P _).1 (h_le_267.2 hmem _ to_homogeneous_elimination_data)


def local_interpolation_functional (hC : Bou_101) (X : Frame Ω F) (P : Place_1 Ω F) : F →ₗ[Ω] Ω where
  toFun := X.exists_residue_specialization P
  map_add' f g := (hC.field_algebra_condition_23 Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.field_algebra_condition_23 Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem interpolation_eq_specialization (hC : Bou_101) (X : Frame Ω F) (P : Place_1 Ω F) (f : F) : local_interpolation_functional hC X P f = X.exists_residue_specialization P f :=
  rfl

def exi_114 (hC : Bou_101) (X : Frame Ω F) (S : Finset (Place_1 Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, local_interpolation_functional hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem trace_bound_eq_sum_coeff_eval (hC : Bou_101) (X : Frame Ω F) (S : Finset (Place_1 Ω F)) (h : F) (q : X.R 2 0) :
    exi_114 hC X S h q = ∑ P ∈ S, X.exists_residue_specialization P (h * q) :=
  rfl

theorem local_order_bound_div_derivative (hC : Bou_101) (X : Frame Ω F) (P : Place_1 Ω F) {u : F} (hu : P.finrank_le_sum_local_contributions 0 u) :
    P.finrank_le_sum_local_contributions (X.K P) (u / X.D P.exists_bounded_homogeneous_reduction) := by
  obtain ⟨hD0, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P (P.rec_101 hC.algebraic_extension_condition_3)
  have hi : P.finrank_le_sum_local_contributions (X.K P) (X.D P.exists_bounded_homogeneous_reduction)⁻¹ := Or.inr (by rw [P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hD0]; omega)
  simpa [div_eq_mul_inv] using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 hu hi

theorem exists_nonzero_residue_sum_1 (hC : Bou_101) (X : Frame Ω F) (S : Finset (Place_1 Ω F)) {P : Place_1 Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.exists_residue_specialization Q (h * q) ≠ 0 := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  set z := P.exists_bounded_homogeneous_reduction
  have hz : P.valuation_pow_degree_le_of_total_degree_le z = 1 := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 : z ≠ 0 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨hD0, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  set m : ℤ := -X.K P - 1 - P.valuation_pow_degree_le_of_total_degree_le q
  obtain ⟨h, hh⟩ := hC.weak_approximation Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.valuation_pow_degree_le_of_total_degree_le q)
  refine ⟨h, ?_⟩
  have h_ne_zero_321 : z ^ m ≠ 0 := zpow_ne_zero _ h_loc_8439
  have h_le_1494 : P.valuation_pow_degree_le_of_total_degree_le (z ^ m) = m := by rw [P.valuation_exponent_zpow_1 hM h_loc_8439, hz, mul_one]
  have h_mem_8 : P.valuation_pow_degree_le_of_total_degree_le h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, h_le_1494]
    · rw [← hsum, P.order_add_of_order_lt_1 hC h_ne_zero_321 (by omega), h_le_1494]
  have log_height_linear_family : h ≠ 0 := by
    intro e
    rw [e, Place_1.valuation_eq_exp_neg_order] at h_mem_8
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact h_ne_zero_321 e'
    · simp only [ite_true, e, zero_sub, P.valuation_neg hM, h_le_1494] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.finrank_le_sum_local_contributions (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q log_height_linear_family hq, h_mem_8]; omega)
    rw [hC.algebra_condition_2 Ω F X P z (h * q) hz hg]
    have eva_108 : h * q * z / X.D z ≠ 0 := by
      simp [log_height_linear_family, hq, h_loc_8439, hD0]
    have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le (h * q * z / X.D z) = 0 := by
      rw [P.ord_div hM (by simp [log_height_linear_family, hq, h_loc_8439]) hD0, hM Ω F P _ _ (mul_ne_zero log_height_linear_family hq) h_loc_8439,
        hM Ω F P h q log_height_linear_family hq, h_mem_8, hz]
      omega
    exact (P.value_ne_zero_iff_order_eq_zero hC eva_108 (Or.inr h_loc_11950.ge)).2 h_loc_11950
  · intro Q hQ hQP
    apply hC.polynomial_algebra_condition_6 Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.place_bound_const_mul hM e (Or.inr le_rfl : Q.finrank_le_sum_local_contributions (Q.valuation_pow_degree_le_of_total_degree_le q) q)
    exact Q.place_order_antitone (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem coordinate_transfer_of_automorphism (hC : Bou_101) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (Place_1 Ω F))
    {P : Place_1 Ω F} (hP : P ∈ S) : LinearMap.range (exi_114 hC X S) = ⊤ := by
  have hW : (LinearMap.range (exi_114 hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := exists_nonzero_residue_sum_1 hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (exi_114 hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.ResidueDerivationData

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module w_arith.IntermediateFieldIndependence_2 ResidueDerivationData
open scoped Classical Matrix

theorem valuation_restriction_property_holds : valuation_restriction_property_8 := by
  intro k transcendence_basis_specialization_step L Ω F _ _ _ _ _ _ t hB hg C r ξ d a exists_normalized_moment_derivative h_le_6417 hlift galois_compatibility_of_surjective_hom
  have hC : Bou_101 := k.has_100
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.field_algebra_condition_18 Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => translated_coordinate_estimate X a (η j) with hκ
  have h_le_2775 : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (finite_places_failing_local_contribution_bound (Ω := Ω) hC X.x).toFinset with h_loc_17124
  have hS : ∀ P : Place_1 Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [h_loc_17124, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.field_algebra_condition_4]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.field_algebra_condition_20 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.field_algebra_condition_4] at this
    exact frame_ne_scalar X c hc
  have h_loc_18213 : ∀ i, ∃ h, exi_114 hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (exi_114 hC X S) := by
      rw [coordinate_transfer_of_automorphism hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using h_loc_18213
  obtain ⟨B, h_le_3745⟩ := coordinate_dichotomy_1 hC X hlift
  set T := S ∪ B with hT
  set h_loc_3855 : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with h_arg_9099
  set g : Place_1 Ω F → F := fun P => a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction - ∑ j, κ j • h_loc_3855 P.R j with hg'
  have house_zero_2 : ∀ P j, P ∉ S → h_loc_3855 P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [h_loc_3855, hP]
  have hon : ∀ P j, P ∈ S → h_loc_3855 P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [h_loc_3855, hP]
  have h_loc_16134 : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.exists_residue_specialization P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have h_loc_23657 : ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions (-(2 * X.K P)) q := fun P => by
      have := (hC.algebraic_extension_condition_1 Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.exists_residue_specialization P (g P * q) = X.exists_residue_specialization P (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) -
        ∑ j, κ j * X.exists_residue_specialization P (h_loc_3855 P.R j * q) := fun P => by
      rw [← interpolation_eq_specialization hC, ← interpolation_eq_specialization hC]
      have : g P * q = q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction - ∑ j, κ j • (h_loc_3855 P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [interpolation_eq_specialization]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.exists_residue_specialization P (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) = translated_coordinate_estimate X a q := by
      rw [translated_coordinate_estimate, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra h_le_7061
      apply hP
      apply hC.polynomial_algebra_condition_6 Ω F X P
      have h1 := P.place_bound_const_mul hM (h_loc_23657 P) (local_order_bound_div_derivative hC X P (h_le_3745 P fun hb => h_le_7061 (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.place_order_antitone (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.exists_residue_specialization P (h_loc_3855 P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [house_zero_2 P j hP, zero_mul, ← interpolation_eq_specialization hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, trace_bound_eq_sum_coeff_eval]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← h_le_2775]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, h_loc_21738, h_loc_20704⟩ := (hC.dual_intermediate_field_bound Ω F X (-X.K) T g).2 h_loc_16134
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : CompatibleReductionLift d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, translated_coordinate_estimate X a' q = translated_coordinate_estimate X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := transcendence_basis_specialization_step.submodule_bound L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.reindex_witness_function L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, exists_normalized_moment_derivative, h_le_6417, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : Place_1 Ω F, X.exists_residue_specialization y (h_loc_3855 y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← trace_bound_eq_sum_coeff_eval hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra h_loc_14536
      apply hP
      simp [house_zero_2 P i h_loc_14536, ← interpolation_eq_specialization hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 y (y.rec_101 hC.algebraic_extension_condition_3)
    have he : a' y.exists_bounded_homogeneous_reduction / X.D y.exists_bounded_homogeneous_reduction - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, h_loc_3855, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.finrank_le_sum_local_contributions (X.K y) (a' y.exists_bounded_homogeneous_reduction / X.D y.exists_bounded_homogeneous_reduction - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.local_bound_neg hM (h_loc_21738 y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have h_mem_824 : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.exists_bounded_homogeneous_reduction / X.D y.exists_bounded_homogeneous_reduction := by simp [g, house_zero_2 y _ hyS]
      have hf := h_loc_20704 y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.local_bound_sub hM hC.to_add_valuation_1 (local_order_bound_div_derivative hC X y (h_le_3745 y h_mem_824)) hf
  ·
    intro v wed_100
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun wed_100 i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := galois_compatibility_of_surjective_hom (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← h_le_2775] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
