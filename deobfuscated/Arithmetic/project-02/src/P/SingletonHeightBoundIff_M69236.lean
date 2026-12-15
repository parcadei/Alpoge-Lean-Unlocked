import P.DerivationEqOnTranscendenceBasis_M71395
noncomputable section
namespace w_arith.EffectiveForm_1.DegreeBounds
open IntermediateFieldIndependence_2

abbrev local_section_family (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → Place_1 ℂ (C π x).K)

abbrev local_section_family_1 (Γ : AnalyticLocalSection) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def thi_100 (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, local_section_family Γ C W π x → (local_section_family_1 Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : Place_1 ℂ (C π x).K),
    Q.finrank_le_sum_local_contributions 1 ((C π x).bounded_aeval_of_common_denominator (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem exists_frame_matrix_solution (fd : submodule_model_field_polynomial_condition) (rep : SubmoduleLimitModel) {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).PolynomialGrowthFiltration (n π))
    (hg : ∀ π x, prime_matrix_condition_of_siegel_geometry ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, thi_100 Γ C W (fun π => derivation_eq_on_transcendence_basis (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ period_form_pairing : Bool × ℕ × ℕ → ℂ, ∀ Q : Place_1 ℂ (C π x).K,
      Q.finrank_le_sum_local_contributions 1 ((C π x).bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis (g π) (n π)) period_form_pairing) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨period_form_pairing, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (derivation_eq_on_transcendence_basis (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨period_form_pairing, hf⟩
  choose period_form_pairing hyw using this
  exact ⟨fun p => period_form_pairing p.1 p.2, hyw⟩

abbrev extend_local_section_2 (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, thi_100 Γ C W D π x a y) : AnalyticLocalSection :=
  Γ.ext (local_section_family Γ C W) (local_section_family_1 Γ W) (thi_100 Γ C W D) h

abbrev extend_with_witnesses (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, thi_100 Γ C W D π x a y) : AnalyticLocalSection :=
  (((Γ.exists_common_coordinate_indexing W).linear_differential_operator_identity).exists_exponential_counting_parameters fun _ => Bool × ℕ × ℕ).ext (fun p x => local_section_family Γ C W p.1.1 x.1)
    (fun p => local_section_family_1 Γ W p.1.1) (fun p x a y => thi_100 Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def frame_witness_extension (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, thi_100 Γ C W D π x a y) :
    Hom ((((extend_local_section_2 Γ C W D h).exists_common_coordinate_indexing W).linear_differential_operator_identity).exists_exponential_counting_parameters fun _ => Bool × ℕ × ℕ) (extend_with_witnesses Γ C W D h) :=
  ⟨fun p => p, SublatticeShiftAndTailConditions.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev period_function_space (Γ : AnalyticLocalSection) (W : Γ.P → Type) : AnalyticLocalSection := ((Γ.exists_common_coordinate_indexing W).linear_differential_operator_identity).exists_exponential_counting_parameters fun _ => Bool × ℕ × ℕ

abbrev singleton_height_bound_iff (Γ : AnalyticLocalSection) (W : Γ.P → Type) : (period_function_space Γ W).P → Type := fun p => local_section_family_1 Γ W p.1.1

abbrev family_projection_1 (Γ : AnalyticLocalSection) (W : Γ.P → Type) : Hom ((period_function_space Γ W).exists_exponential_counting_parameters (singleton_height_bound_iff Γ W)) Γ :=
  (Hom.family_projection _ _).trans ((Hom.family_projection _ _).trans ((Hom.period_uniformization_nat_cast _).trans (Hom.reindex_projection Γ W)))

theorem frame_witness_bound (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (rel : polynomial_absolute_value_bound) (kl : TranscendentalParameterRules) {Γ : AnalyticLocalSection}
    {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : TranscendentalParameter Γ C) (packing_degree_bound_1 : SublatticeShiftAndTailConditions D)
    (h : ∀ π x a, ∃ y, thi_100 Γ C W D π x a y) :
    place_family_condition_1 (extend_local_section_2 Γ C W D h) ((Hom.extension_to_section Γ _ _ _ h).transcendental_second_coordinate C) W fun π x => ULift.down x.2 := by
  have E := dl.polynomial_criterion_3 (Γ := period_function_space Γ W)
    (Y := fun p x => local_section_family Γ C W p.1.1 x.1) (W := singleton_height_bound_iff Γ W)
    (r := fun p x a y => thi_100 Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).finrank_le_sum_local_contributions 1 ((C p.1.1 x.1).bounded_aeval_of_common_denominator p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).bounded_aeval_of_common_denominator (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).bounded_aeval_of_common_denominator p.2 x.2)) ?_ ?_
  · exact matrix_abs_value.pull E (frame_witness_extension Γ C W D h)
  · have hc0 := hc.pull (family_projection_1 Γ W)
    have hu := kl.el hc0 (packing_degree_bound_1.comp (family_projection_1 Γ W).inertia_action_of_finite_order)
      (parameterized_family_precomp_1 (V := fun _ => Bool × ℕ × ℕ) (dl.var (singleton_height_bound_iff Γ W)) fun p m => (p.1.2, m))
    have wed_100 := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id')
      ((dl.var (Γ := (Γ.exists_common_coordinate_indexing W).linear_differential_operator_identity) fun _ => Bool × ℕ × ℕ).pull (Hom.family_projection (period_function_space Γ W) (singleton_height_bound_iff Γ W)))
    exact matrix_abs_value_of_compatible_sections dl tendsto_coeff_sum_smul rel kl hc0 hu wed_100
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, wed_100⟩ => (hr _ _).1 hQ ▸ wed_100⟩

end w_arith.EffectiveForm_1.DegreeBounds
