import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



open CategoryTheory AlgebraicGeometry SchemeFamilyOverRationals

def derivation_to_dual_numbers {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def derivation_of_dual_number_lift {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem mordell_family_scheme_construction (G : ValuationChainHypotheses) (rank : polynomial_map_family_condition) (tangent : Tangent_1)
    (SchemeConstruction : number_field_valuation_condition_4) (dual_integrality_2 : ded_100) (restrict : absolute_value_valuation_compatibility)
    (witt_field_condition_1 : affine_open_dedekind_model)
    (finite_field_of_reduction : valuation_absolute_value_condition_2) (h_arg_4286 : polynomial_level_space) (Φ : SchemeFamilyOverRationals) (E : Type) [Field E]
    [CharZero E] (φ : Φ.DifferentialMatrixModel E) (z : φ.C.X) : Φ.admissible_place (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.exists_siegel_combination_matrix (φ.i z)
  rw [(finite_field_of_reduction Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : combine_projector_height_bounds φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have h_loc_11508 : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, h_loc_11508⟩
  have hq : combine_projector_height_bounds φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨h_loc_18833, h_loc_14970⟩ := h_arg_4286 Φ E φ χ.toFinitePadicDifferentialData
  obtain ⟨t, ρ, hR⟩ := h_loc_18833 hq
  obtain ⟨hG, h_loc_18154, h_loc_2874, hlift⟩ := h_loc_14970 t ρ hR
  set local_pair_relation := Algebra.adjoin E (Set.range ρ) with hlo_118
  let k : Type := φ.C.X.residueField z
  have exi_115 : ∃ aeval_ad_mul_vec_eq_zero_descends : localRing_1 z →+* k, ∀ f, aeval_ad_mul_vec_eq_zero_descends f ≠ 0 ↔ is_unit_at z f.1 := by
    have height_linear_forms_le : combine_projector_height_bounds (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (dual_integrality_2 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : localRing_1 z ≤ localRing_1 (combine_projector_height_bounds (φ.C.X.fromSpecResidueField z)) := by rw [height_linear_forms_le]
    have hu : ∀ g, is_unit_at (combine_projector_height_bounds (φ.C.X.fromSpecResidueField z)) g ↔ is_unit_at z g := by
      rw [height_linear_forms_le]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨aeval_ad_mul_vec_eq_zero_descends, h_loc_5497⟩ := exi_115
  have hle : ∀ r ∈ local_pair_relation, r ∈ localRing_1 z := by
    intro r hr
    have hr' : r ∈ exists_polynomial_of_independent_ratios (φ.i ⁻¹ᵁ χ.U) := by rw [← h_loc_2874]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((SchemeConstruction φ.C.X).2.2 _ h a z h_loc_11508).1
  let ev : local_pair_relation →+* k :=
    { toFun := fun r => aeval_ad_mul_vec_eq_zero_descends ⟨r.1, hle r.1 r.2⟩
      map_one' := aeval_ad_mul_vec_eq_zero_descends.map_one
      map_mul' := fun x y => aeval_ad_mul_vec_eq_zero_descends.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := aeval_ad_mul_vec_eq_zero_descends.map_zero
      map_add' := fun x y => aeval_ad_mul_vec_eq_zero_descends.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.toFinitePadicDifferentialData.B →+* local_pair_relation := ρ.codRestrict local_pair_relation (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra local_pair_relation k := ev.toAlgebra
  let h_loc_17204 : Algebra E k := (ev.comp (algebraMap E local_pair_relation)).toAlgebra
  let mem_period_index_set : Algebra χ.toFinitePadicDifferentialData.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.toFinitePadicDifferentialData.A k :=
    ((ev.comp ρ').comp (algebraMap χ.toFinitePadicDifferentialData.A χ.toFinitePadicDifferentialData.B)).toAlgebra
  have : IsScalarTower E local_pair_relation k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.toFinitePadicDifferentialData.A χ.toFinitePadicDifferentialData.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_mem_816 : ∀ b, algebraMap χ.toFinitePadicDifferentialData.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (SchemeConstruction Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', wed_100, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (dual_integrality_2 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 wed_100
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra eva_108
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (h_loc_5497 _).1 eva_108
  have hfst : ∀ x, ρ (algebraMap χ.toFinitePadicDifferentialData.A χ.toFinitePadicDifferentialData.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.toFinitePadicDifferentialData.A χ.toFinitePadicDifferentialData.B k, ∃ D : Derivation E local_pair_relation k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (derivation_to_dual_numbers d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, derivation_to_dual_numbers, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg aeval_ad_mul_vec_eq_zero_descends (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, derivation_to_dual_numbers, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap local_pair_relation k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [derivation_to_dual_numbers]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E local_pair_relation r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap local_pair_relation k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap local_pair_relation k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨derivation_of_dual_number_lift μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [derivation_to_dual_numbers]
  obtain ⟨d, d', u, f, eva_108⟩ := rank _ _ χ.δ χ.delta_condition k h_mem_816
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have eval2_smul_of_is_homogeneous := (G.ring_algebra_condition_4 E φ.C.field (G.dedekind_domain_data_1 E φ.C).1 local_pair_relation
    (witt_field_condition_1 E φ.C _ local_pair_relation h_loc_18154 h_loc_2874)).2
  have := tangent E local_pair_relation k eval2_smul_of_is_homogeneous D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact eva_108 this

theorem scheme_construction_criterion : local_dimension_condition := by
  intro G rank tangent SchemeConstruction dual_integrality_2 restrict witt_field_condition_1 finite_field_of_reduction h_arg_4286 Φ E _ _ φ
  have key := mordell_family_scheme_construction G rank tangent SchemeConstruction dual_integrality_2 restrict witt_field_condition_1
    finite_field_of_reduction h_arg_4286 Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
