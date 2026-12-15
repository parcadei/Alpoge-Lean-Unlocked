import P.InvariantPairApproximationIff_M66608

noncomputable section

namespace w_arith.EffectiveForm_1.FieldGenerators_2

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

variable {Γ Γ' : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (ρ : Hom Γ' Γ) : EffectiveForm_1.BoundedCurveFrames Γ' (ρ.transcendental_second_coordinate C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.inertia_action_of_finite_order, P.homogeneous_system_of_integral_extension.pull ρ⟩

theorem exists_radius_bounded_sum {P : Type} [Pol_100 P] {n : P → ℕ} (h : SublatticeShiftAndTailConditions n) (j : ∀ π, Fin (n π + 1)) : SublatticeShiftAndTailConditions fun π => (j π : ℕ) :=
  h.hei_100 fun π => Nat.le_of_lt_succ (j π).2

theorem subgroup_growth_fin_succ {P : Type} [Pol_100 P] {n : P → ℕ} (h : SublatticeShiftAndTailConditions n) : subgroup_growth_condition fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem bounded_sum_card_fin {P : Type} [Pol_100 P] {n : P → ℕ} (h : SublatticeShiftAndTailConditions n) :
    SublatticeShiftAndTailConditions fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : AnalyticAlgebraicHypotheses)
include H

theorem lifted_constraint_subspace {n : Γ.P → ℕ} {a} (hC : TranscendentalParameter Γ C) (hn : SublatticeShiftAndTailConditions n)
    (ha : parameterized_family_condition Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : matrix_abs_value Γ fun π x => ProjectiveImageCriterion (a π x) (C π x).z := by
  have integral_coordinate_specialization := (subgroup_growth_fin_succ hn).witt_filtration_finset_prod (subgroup_growth_fin_succ hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC integral_coordinate_specialization (coordinate_family_compatible.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine matrix_abs_value.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.exists_block_witness integral_coordinate_specialization fun Γ' ρ t => H.homogeneous_term_weight.ne (ha.pullback_of_parameter_condition ρ t) H.homogeneous_term_weight.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.inertia_action_of_finite_order
    exact H.fn.smul c (ha.pullback_of_parameter_condition ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (exists_radius_bounded_sum hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (exists_radius_bounded_sum hn' fun π => (t π).2)))

theorem range_condition_of_family (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) {a} (ha : scalar_family_condition Γ a) : matrix_abs_value Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.exists_block_witness (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.homogeneous_term_weight.eq (P.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ i) (ha.pull ρ)

theorem homogeneous_pullback_comparison (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) : matrix_abs_value Γ fun π x => PolynomialIdentityWitness (X π x) (b π x) := by
  refine matrix_abs_value.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : Place_1 ℂ (C π x).K, (y.finrank_le_sum_local_contributions 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.finrank_le_sum_local_contributions (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.exists_integral_tuple_nonvanishing y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.hom_bound (.witt_filtration_finset_prod (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.polynomial_bound_eq_2 P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.homogeneous_term_weight.eq (P.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ fun π => (t π).1) (P.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.integral_series_of_derivative_unit P'.cur P'.x hQ)) (range_condition_of_family H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem matrix_bound_of_bounded_sum {N : Γ.P → ℕ} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hN : SublatticeShiftAndTailConditions N) :
    matrix_abs_value Γ fun π x => frame_coordinate_bound (N π) (X π x) (b π x) := by
  unfold frame_coordinate_bound
  refine H.defs.hom_bound (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ i
  refine H.defs.or (H.defs.exists_fin_indexed_witness (hN.comp ρ.inertia_action_of_finite_order) fun Γ'' ρ' n hn => H.homogeneous_term_weight.eq (hb.pull ρ') (H.homogeneous_term_weight.nat hn))
    (H.pl.exists_polynomial_witness P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.integral_series_of_derivative_unit P''.cur P''.x hQ))
    (H.homogeneous_term_weight.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem range_eq_grid_zero_set {L M : Γ.P → ℕ} {Q} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hL : SublatticeShiftAndTailConditions L) (hM : SublatticeShiftAndTailConditions M)
    (hQ : place_family_condition_1 Γ C (fun π => Fin (M π)) Q) : matrix_abs_value Γ fun π x => Set.range (Q π x) = eq_zero_of_grid_vanishing (X π x) (b π x) (L π) := by
  refine matrix_abs_value.congr (R := fun π x => ∀ y : Place_1 ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.finrank_le_sum_local_contributions 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.polynomial_bound_eq_2 P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have wed_100 := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.inertia_action_of_finite_order
    refine H.defs.iff (H.defs.exists_block_witness (.fin (hM.comp ρ.inertia_action_of_finite_order)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (range_condition_of_family H P' wed_100))
        (H.defs.exists_block_witness (.witt_filtration_finset_prod (.fin P'.card) (.witt_filtration_finset_prod (.fin P'.card) (subgroup_growth_fin_succ hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).pullback_of_parameter_condition ρ' j) (hy.pull ρ')
    · have h1 := P'.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ' fun π => (t π).1
      exact H.homogeneous_term_weight.eq (wed_100.pull ρ') (H.homogeneous_term_weight.add h1 (H.homogeneous_term_weight.mul (H.homogeneous_term_weight.nat (exists_radius_bounded_sum (hL'.comp ρ'.inertia_action_of_finite_order)
        fun π => (t π).2.2)) (H.homogeneous_term_weight.sub (P'.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem exists_integral_tuple_of_valuation_bound {w L : Γ.P → ℕ} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hL : SublatticeShiftAndTailConditions L) :
    matrix_abs_value Γ fun π x => InvariantPairApproximation (X π x) (s π) (w π) (L π) := by
  refine matrix_abs_value.congr (R := fun π x => ∃ d ≤ L π, frobenius_filtration_independence_bound ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [invariant_pair_approximation_iff, map_ne_zero_and_degree_eq H.frobenius_filtration_independence_bound]
  exact H.defs.exists_fin_indexed_witness hL fun Γ' ρ d hd => H.defs.and (H.pl.h_arg_7234 (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem exists_integer_basis_of_coeff_bound {w r : Γ.P → ℕ} {f} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hw : SublatticeShiftAndTailConditions w) (hr : SublatticeShiftAndTailConditions r)
    (hf : coordinate_family_compatible Γ C (fun π => Fin (r π)) f) : matrix_abs_value Γ fun π x => Dua_100 (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.filtered_piece_le_homogeneous_image P.cur P.x hw (.fin hr) hf)

theorem bounded_frame_scalar_pullback (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) {c} (hc : scalar_family_condition Γ c) {ψ : ∀ π x, Place_1 ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q, place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q → scalar_family_condition Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    scalar_family_condition Γ fun π x => pointwise_sum_mem (X π x) (c π x) (ψ π x) :=
  H.pl.pointwise_sum_mem P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (not_mem_range_of_order_neg _ _)) h

theorem mixed_moment_matrix_condition (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) {l m n : Γ.P → ℕ} (hl : SublatticeShiftAndTailConditions l) (hm : SublatticeShiftAndTailConditions m) (hn : SublatticeShiftAndTailConditions n) {φ}
    (hφ : compatible_field_section Γ C φ) : scalar_family_condition Γ fun π x => exists_eq_of_mixed_moments (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine bounded_frame_scalar_pullback H P (H.homogeneous_term_weight.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.homogeneous_term_weight.mul (H.homogeneous_term_weight.mul (H.pl.val c hQ (hφ.pull ρ)) (H.homogeneous_term_weight.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.inertia_action_of_finite_order))) (H.homogeneous_term_weight.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.inertia_action_of_finite_order))

theorem trace_bound_scalar_condition (wed_100 : Val.EquivariantRadialContraction) {u φ} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hu : parameterized_family_condition Γ (fun π => Fin (s π)) u)
    (hφ : compatible_field_section Γ C φ) (h : ∀ π x, PolynomialIdentityWitness (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    scalar_family_condition Γ fun π x => exi_114 (X π x) (b π x) (u π x) (φ π x) := by
  refine H.homogeneous_term_weight.graph fun Γ₁ ρ₁ a ha => matrix_abs_value.congr ?_ fun π x => trace_bound_eq_iff wed_100 (h _ _).1 (h _ _).2 _ _
  refine H.defs.exists_hom_witness fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have finite_index_system_data := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.polynomial_bound_eq_2 fun h_arg_11239 h_loc_20279 c hc => ?_) (H.homogeneous_term_weight.eq (ha.pull ρ₂)
    (H.homogeneous_term_weight.sum (bounded_sum_card_fin P₂.card) fun h_arg_11239 h_loc_20279 i _ => H.homogeneous_term_weight.mul (finite_index_system_data.pullback_of_parameter_condition h_loc_20279 i) (hr.pullback_of_parameter_condition h_loc_20279 i)))
  have P₃ := pull P₂ h_loc_20279
  refine H.defs.imp (H.defs.not (range_condition_of_family H P₃ hc)) (H.homogeneous_term_weight.eq (bounded_frame_scalar_pullback H P₃ hc fun h_arg_3606 h_arg_9698 Q hQ => ?_)
    (H.homogeneous_term_weight.sum (bounded_sum_card_fin P₃.card) fun h_arg_3606 h_arg_9698 i _ => ?_))
  · exact H.pl.val (P₃.cur.pull h_arg_9698) hQ ((φ₂.pull h_loc_20279).pull h_arg_9698)
  · exact H.homogeneous_term_weight.div ((hr.pull h_loc_20279).pullback_of_parameter_condition h_arg_9698 i) (H.homogeneous_term_weight.sub (hc.pull h_arg_9698) (P₃.homogeneous_system_of_integral_extension.pullback_of_parameter_condition h_arg_9698 i))

theorem matrix_abs_value_polynomial_direction {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : SublatticeShiftAndTailConditions s) (hr : SublatticeShiftAndTailConditions r) (hn : SublatticeShiftAndTailConditions n') (ha : SublatticeShiftAndTailConditions a)
    (hp : ∀ π j, primrec_homogeneous_vanishing_bound (p π j) ≤ a π) (hb : parameterized_family_condition Γ (fun π => Fin (s π)) b)
    (hu : parameterized_family_condition Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    matrix_abs_value Γ fun π x => polynomial_direction_condition (p π) (b π x) (u π x) := by
  have d : parameterized_family_condition Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := parameterized_family_condition.intro fun Γ' ρ j =>
    H.homogeneous_term_weight.aeval _ (((ha.add (ha.mul ha)).comp ρ.inertia_action_of_finite_order).hei_100 fun π => pderiv_vanishing_bound _ _ (hp _ _)) (hb.pull ρ)
  unfold polynomial_direction_condition
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.homogeneous_term_weight.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.homogeneous_term_weight.indep (.fin hn) (.fin hs) d) (H.defs.hom_bound (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.homogeneous_term_weight.eq (H.homogeneous_term_weight.aeval _ ((ha.comp ρ₁.inertia_action_of_finite_order).hei_100 fun π => hp _ _) (hb.pull ρ₁)) H.homogeneous_term_weight.zero)
    (H.defs.hom_bound (.fin (hr.comp ρ₁.inertia_action_of_finite_order)) fun Γ₂ ρ₂ l => ?_)
  refine H.homogeneous_term_weight.eq (H.homogeneous_term_weight.sum (bounded_sum_card_fin ((hs.comp ρ₁.inertia_action_of_finite_order).comp ρ₂.inertia_action_of_finite_order)) fun h_arg_11239 h_loc_20279 i _ => ?_) H.homogeneous_term_weight.zero
  exact H.homogeneous_term_weight.mul (((hu.pull ρ₁).pull ρ₂).pullback_of_parameter_condition h_loc_20279 fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).pullback_of_parameter_condition h_loc_20279 fun π => (j _, i π))

end w_arith.EffectiveForm_1.FieldGenerators_2
