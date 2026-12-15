import P.FgAdjoinAndIsTranscendenceBasis_M92710
import P.ExistsFullRootPresentation_M42324

noncomputable section

namespace w_arith.EffectiveForm_1.weighted_sum_le_height_error

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds IntermediateFieldPolynomial_7 ValuedFieldExtensions_5.wit_100.SignedPairingIdentities
open scoped Classical

abbrev FilteredNilpotentGenerators (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → Place_1 k K) (w : ℕ) (σ : Fin r → Fin M) (A : FilteredNilpotentGenerators r M → k) (f : Fin r → K) :
    Prop := Dua_100 X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → Place_1 k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : FilteredNilpotentGenerators r M → k} {f f' : Fin r → K}

theorem Dual.exists_adjoin_coeffs_of_valuation_cover (h : Dual X Q w σ A f) : (derivation_bound_of_polynomial_system Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [IsCurveFunctionField k K] {s L : ℕ} {b : Fin s → k} (hb : PolynomialIdentityWitness X b) (hw : 0 < w) (hL : InvariantPairApproximation X s w L)
  (hQ : Set.range Q = eq_zero_of_grid_vanishing X b L)
include hb hw hL hQ

theorem Dual.plane_interpolation_bound (chart_linear_comp_eq_transition : FieldPointFunctor) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ Dua_100.pow_mul_mem_of_span_mul_le h'.1 i)
  have e := ((chart_linear_comp_eq_transition k K X s b hb L w M Q r f hw hL hQ (Dua_100.pow_mul_mem_of_span_mul_le h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.exists_adjoin_coeffs_of_valuation_cover, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.exists_adjoin_coeffs_of_valuation_cover]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem exists_integral_trace_denominator (no : Data_1.RelatedMatrixImages) (h : Dua_100 X w f) : ∃ (σ : Fin r → Fin M) (A : FilteredNilpotentGenerators r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (Dua_100.pow_mul_mem_of_span_mul_le h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : IntegralZeroSetBounds.EquivariantRadialContraction) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [IsCurveFunctionField k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : Place_1 k K → Place_1 k' K'} (hx : X'.x = j X.x)
    (hl : TwoPointTestFunction (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : PlaceSpecialization (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have aev_100 (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.filtered_piece_le_homogeneous_image _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, aev_100, val]⟩

end

theorem parameterized_nilpotent_family (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) {Γ : AnalyticLocalSection} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : BoundedCurveFrames Γ C X s b) (hr : SublatticeShiftAndTailConditions r) (hM : SublatticeShiftAndTailConditions M)
    (hA : parameterized_family_condition Γ (fun π => FilteredNilpotentGenerators (r π) (M π)) A) (hQ : place_family_condition_1 Γ C (fun π => Fin (M π)) Q) :
    matrix_abs_value Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := nhds_within_eq_of_generation_bounds.fn.transcendental_place_condition h.cur
  obtain ⟨e, cartan_sum_bracket_generators, he⟩ := h.x.1
  refine nhds_within_eq_of_generation_bounds.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((nhds_within_eq_of_generation_bounds.form ℂ _).form _ w _ (Dua_100.pow_mul_mem_of_span_mul_le hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := subgroup_growth_condition.fin (hr.comp ρ.inertia_action_of_finite_order)
  have weighted_polynomial_value := subgroup_growth_condition.fin (hM.comp ρ.inertia_action_of_finite_order)
  refine nhds_within_eq_of_generation_bounds.defs.and (wl.basis p (.const w) (hr.comp ρ.inertia_action_of_finite_order) hf) (nhds_within_eq_of_generation_bounds.defs.and
    (nhds_within_eq_of_generation_bounds.defs.hom_bound (fr.witt_filtration_finset_prod fr) fun Γ'' υ t => nhds_within_eq_of_generation_bounds.homogeneous_term_weight.eq ((hA.pull ρ).pullback_of_parameter_condition υ fun π => .inl ((t π).1, σ _ (t π).2))
      (nhds_within_eq_of_generation_bounds.homogeneous_term_weight.nat ((SublatticeShiftAndTailConditions.const 1).hei_100 fun π => by split_ifs <;> simp)))
    (nhds_within_eq_of_generation_bounds.defs.and (coordinate_matrix_compatibility nhds_within_eq_of_generation_bounds p.cur fr weighted_polynomial_value (fg_adjoin_and_is_transcendence_basis (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (coordinate_matrix_compatibility nhds_within_eq_of_generation_bounds (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr weighted_polynomial_value (fg_adjoin_and_is_transcendence_basis (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (coordinate_family_compatible.intro fun Γ'' υ i => nhds_within_eq_of_generation_bounds.fn.aev_100 (p.cur.pull υ) (p.x.pull υ) (hf.pullback_of_parameter_condition υ i)))))

structure HomogeneousEliminationData where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : Pol_100 HomogeneousEliminationData := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem polynomial_expression_bound_of_block (π : HomogeneousEliminationData) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem inertia_action_of_finite_order {P : Type} [Pol_100 P] {ρ : P → HomogeneousEliminationData} (h : SublatticeShiftAndTailConditions ρ) : (SublatticeShiftAndTailConditions fun π => (ρ π).g) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).n) ∧
    (SublatticeShiftAndTailConditions fun π => (ρ π).N) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).s) ∧ (SublatticeShiftAndTailConditions fun π => (ρ π).M) ∧ SublatticeShiftAndTailConditions fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.bounded_sum_of_size_le_1 fun π => by simp only [polynomial_expression_bound_of_block, expression_bound_nat_cast]; omega

abbrev RelationTerm (π : HomogeneousEliminationData) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (FilteredNilpotentGenerators π.g π.M ⊕ FilteredNilpotentGenerators (dim π.g 2) π.M) ⊕
  FilteredNilpotentGenerators (dim π.g 7) π.M ⊕ FilteredNilpotentGenerators (dim π.g 17) π.M

def extract_weighted_indices (π : HomogeneousEliminationData) : RootEnumerationCertificate (RelationTerm π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : HomogeneousEliminationData) {k K : Type} [Field k] [Field K] [Algebra k K] (y : RelationTerm π → k) (X : Frame k K)

def frame_relation_condition (Q : Fin π.M → Place_1 k K) : Prop :=
  frame_place_condition X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem exists_integral_tuple_of_valuation_bound {s N : ℕ} (h : finrank_adjoin_le_card_of_galois_labels X + s ≤ N) : InvariantPairApproximation X s 32 (33 * N ^ 2) :=
  le_trans (eventual_invariant_pair_approximation h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem frame_relation_condition.germ_rigidity_of_local_constancy {z e Q} (hf : FunctionFieldFrameBounds π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : frame_relation_condition π y X Q) :
    ∃ D : MarkedFrame k K π.g π.s π.M, D.PolynomialBranchConditions (33 * π.N ^ 2) ∧ (extract_weighted_indices π).map y = D.exists_integral_matrix_of_real_roots ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.prime_matrix_condition_of_siegel_geometry, hf.branch, h0.1, exists_integral_tuple_of_valuation_bound hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [extract_weighted_indices, RootEnumerationCertificate.map, MarkedFrame.exists_integral_matrix_of_real_roots, RootEnumerationCertificate.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def StableLiftFamily (π : HomogeneousEliminationData) (y : RelationTerm π → ℂ) (C : ComplexFieldWithCoordinates) : Prop := ∃ X e,
  FunctionFieldFrameBounds π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, frame_relation_condition π y X Q

theorem stable_lift_of_transcendental_parameter (nhds_within_eq_of_generation_bounds : AnalyticAlgebraicHypotheses) (wl : ProjectiveModelCriteria) (Γ : AnalyticLocalSection) (ρ : Γ.P → HomogeneousEliminationData) (y : ∀ π, Γ.X π → RelationTerm (ρ π) → ℂ) (C)
    (h : SublatticeShiftAndTailConditions ρ) (hy : parameterized_family_condition Γ (fun π => RelationTerm (ρ π)) y) (hC : TranscendentalParameter Γ C) :
    matrix_abs_value Γ fun π x => StableLiftFamily (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := inertia_action_of_finite_order h
  refine wl.bounded_parameter_frame_relation (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, frame_relation_condition (ρ π) (y π x) X Q) hC hs
    (fg_adjoin_and_is_transcendence_basis hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : BoundedCurveFrames Γ' (τ.transcendental_second_coordinate C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.inertia_action_of_finite_order, fg_adjoin_and_is_transcendence_basis (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine nhds_within_eq_of_generation_bounds.pl.ex p.cur (.fin (hM.comp τ.inertia_action_of_finite_order)) fun Γ'' υ Q hQ => ?_
  have t := τ.inertia_action_of_finite_order.comp υ.inertia_action_of_finite_order
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (SublatticeShiftAndTailConditions.const (2 * w - 1)).mul (SublatticeShiftAndTailConditions.fg_adjoin_and_is_transcendence_basis (g := fun _ => 1) (hg.comp t))
  exact nhds_within_eq_of_generation_bounds.defs.and (frame_place_condition_of_bounded nhds_within_eq_of_generation_bounds wl p' ((SublatticeShiftAndTailConditions.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (fg_adjoin_and_is_transcendence_basis hy' fun _ j => .inr (.inl j)) hQ) <| nhds_within_eq_of_generation_bounds.defs.and
    (parameterized_nilpotent_family nhds_within_eq_of_generation_bounds wl 1 _ p' (hg.comp t) (hM.comp t) (fg_adjoin_and_is_transcendence_basis hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| nhds_within_eq_of_generation_bounds.defs.and
    (parameterized_nilpotent_family nhds_within_eq_of_generation_bounds wl 2 _ p' (d 2) (hM.comp t) (fg_adjoin_and_is_transcendence_basis hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| nhds_within_eq_of_generation_bounds.defs.and
    (parameterized_nilpotent_family nhds_within_eq_of_generation_bounds wl 7 _ p' (d 7) (hM.comp t) (fg_adjoin_and_is_transcendence_basis hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (parameterized_nilpotent_family nhds_within_eq_of_generation_bounds wl 17 _ p' (d 17) (hM.comp t) (fg_adjoin_and_is_transcendence_basis hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem complex_realization_stable_lift (chart_linear_comp_eq_transition : FieldPointFunctor) (real_imag_entry_realizations : rational_exponent_condition) (π : HomogeneousEliminationData) (C : ComplexFieldWithCoordinates) : complex_realization_condition .inl fun y => StableLiftFamily π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, FunctionFieldFrameBounds π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ frame_relation_condition π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨h_loc_23187, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, h_le_5040⟩, hc⟩
    have group_action_of_lie_data := exists_integral_tuple_of_valuation_bound hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (h_loc_23187.2 t).symm,
      congrFun (h₁.plane_interpolation_bound hf.branch (by omega) (group_action_of_lie_data.mono (by omega)) h0.1 chart_linear_comp_eq_transition h₁') t,
      congrFun (h₂.plane_interpolation_bound hf.branch (by omega) (group_action_of_lie_data.mono (by omega)) h0.1 chart_linear_comp_eq_transition h₂') t,
      congrFun (h₃.plane_interpolation_bound hf.branch (by omega) (group_action_of_lie_data.mono (by omega)) h0.1 chart_linear_comp_eq_transition h₃') t,
      congrFun (h₄.plane_interpolation_bound hf.branch (by omega) (group_action_of_lie_data.mono (by omega)) h0.1 chart_linear_comp_eq_transition h_le_5040) t]
  refine ((real_imag_entry_realizations ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (countable_tuples_with_range (eq_zero_of_grid_vanishing X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end w_arith.EffectiveForm_1.weighted_sum_le_height_error
