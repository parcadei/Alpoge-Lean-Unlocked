module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra base_field F] [Algebra base_field E]
  [Algebra base_field Ω] [Algebra base_field Ω']

private theorem linear_disjointness_relation {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω} : compatible_field_embeddings a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent base_field x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem compatible_field_embeddings_comp {F' E' : Type} [Field F'] [Field E'] [Algebra base_field F'] [Algebra base_field E']
    {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω} (h : compatible_field_embeddings a b) (k : F' →ₐ[base_field] F) (k' : E' →ₐ[base_field] E) :
    compatible_field_embeddings (a.comp k) (b.comp k') := by
  refine linear_disjointness_relation.2 fun n x hx y e i => ?_
  have := linear_disjointness_relation.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem compatible_embeddings_of_comp {a : F →ₐ[base_field] Ω} {b : E →ₐ[base_field] Ω} (l : Ω →ₐ[base_field] Ω')
    (h : compatible_field_embeddings (l.comp a) (l.comp b)) : compatible_field_embeddings a b :=
  linear_disjointness_relation.2 fun n x hx y e => linear_disjointness_relation.1 h n x hx y (by simpa using congrArg l e)

private theorem local_section_matrix_bound [Algebra base_field ℂ] {ev : Bool → E →ₐ[base_field] ℂ}
    (h : independent_embedding_ranges (E := fun _ => E) ev) : compatible_field_embeddings (ev false) (ev true) := by
  refine linear_disjointness_relation.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin base_field (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem algebra_hom_ext_of_proper_flat {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* base_field} {ψ : L →+* F}
    (h : ProperFlatModel a ψ) {b c : F →ₐ[base_field] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem adjoin_preimage_eq_top_1 [Algebra base_field ℂ] (S : Set ℂ) :
    IntermediateField.adjoin base_field (((↑) : IntermediateField.adjoin base_field S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin base_field S)
  have h_loc_2541 : ((↑) : IntermediateField.adjoin base_field S → ℂ) '' (((↑) : IntermediateField.adjoin base_field S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, h_loc_2541]

private def finite_polynomial_system_estimate (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] point_character_compatible AbelianVariety_1.map_points in
public theorem linear_independence_ring_property : ring_element_condition := by
  intro hF h_le_7967 hPL h_loc_16225 _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have h_loc_22745 := hF.dual_adjoin_property
  obtain ⟨hlo_107, h_loc_10555⟩ := hF.tangent_finrank_eq_trdeg_of_adjoin_eq_top g M hM τ hEven hAlg E x hx
  haveI : Countable E := hlo_107
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have nonvanishing_on_closed_ball_of_frequently := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω] (b : F →ₐ[base_field] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap base_field Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, nonvanishing_on_closed_ball_of_frequently.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap base_field Ω).comp a) = (algebraMap base_field Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt exists_ad_nilpotent_eigenvector_of_row_pairings uniq using fun (Ω : Type) [Field Ω] [Algebra base_field Ω] (b : F →ₐ[base_field] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω')
      (b : F →ₐ[base_field] Ω), A.map_points (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω'),
      Function.Injective (A.map_points (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have h_loc_1426 : ∀ {Ω : Type} [Field Ω] [Algebra base_field Ω] (b c : F →ₐ[base_field] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => algebra_hom_ext_of_proper_flat nonvanishing_on_closed_ball_of_frequently (((hPL K _ A _).2.1 _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _ c)).2 _ (by have := exists_ad_nilpotent_eigenvector_of_row_pairings _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev wed_100 =>
    uniq _ _ _ (hB.point z ev wed_100)
  have h_loc_22547 : ∀ (σ : ℂ ≃ₐ[base_field] ℂ) (b : F →ₐ[base_field] ℂ), (∀ y, σ (b y) = b y) →
      A.map_points ((σ : ℂ →ₐ[base_field] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[base_field] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[base_field] ℂ).comp b = b from AlgHom.ext h]
  have h_loc_2698 : ∀ (σ : ℂ ≃ₐ[base_field] ℂ) (b : F →ₐ[base_field] ℂ),
      A.map_points ((σ : ℂ →ₐ[base_field] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[base_field] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (h_loc_1426 _ _ h) y
  have h_loc_14555 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[base_field] ℂ, BoundedPowerSeriesSum τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((h_loc_10555 Unit).mono fun z ⟨ev, wed_100, _⟩ => ⟨ev (), wed_100 ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have h_exists_63 : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[base_field] ℂ,
        (∀ b, BoundedPowerSeriesSum τ x (finite_polynomial_system_estimate g z b) (ev b)) ∧ independent_embedding_ranges (E := fun _ => E) ev := by
      have h := h_loc_10555 Bool
      rw [← (finite_polynomial_system_estimate g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, wed_100, hi⟩, ⟨eval_sum_eq_zero_map, hv', hi'⟩⟩ := (dense_of_mem_residual ((h_loc_10555 Bool).and h_exists_63)).nonempty
    have exi_115 : eval_sum_eq_zero_map true = ev true :=
      (hF.dual_integrality_2 g M hM τ hEven hAlg E x hx (z true) (ev true) (wed_100 true)).1 _ (hv' true)
    set e₁ : F →ₐ[base_field] ℂ := (ev false).comp j
    set e₂ : F →ₐ[base_field] ℂ := (ev true).comp j
    set e₃ : F →ₐ[base_field] ℂ := (eval_sum_eq_zero_map false).comp j
    have d₁₂ : compatible_field_embeddings e₁ e₂ := compatible_field_embeddings_comp (local_section_matrix_bound hi) j j
    have d₃₂ : compatible_field_embeddings e₃ e₂ := by
      have := compatible_field_embeddings_comp (local_section_matrix_bound hi') j j
      rwa [exi_115] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (wed_100 false)
    have finite_index_system_data : u (z true) = pt ℂ e₂ := val _ _ (wed_100 true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField base_field ℂ := IntermediateField.adjoin base_field S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable base_field := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le base_field S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (h_loc_22745 Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := h_loc_22547 σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := h_loc_22547 σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← finite_index_system_data] at f₂
        have f₃ : A.map_points ((σ : ℂ →ₐ[base_field] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[base_field] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact h_loc_2698 σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[base_field] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[base_field] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[base_field] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin base_field (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((adjoin_preimage_eq_top_1 S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have fderiv_coordinate_map : compatible_field_embeddings i₁ i₂ := compatible_embeddings_of_comp Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have height_bound_prod : independent_embeddings i₁ i₂ := (((h_le_7967 F F).2 Φ i₁ i₂).2.1).2 ⟨fderiv_coordinate_map, top⟩
    have h_loc_511 : compatible_field_embeddings μ i₂ := compatible_embeddings_of_comp Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← finite_index_system_data, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := h_loc_16225 g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have scaled_product_le : compatible_field_embeddings k₁ k₂ := ((((h_le_7967 E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((h_le_7967 E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (compatible_field_embeddings_comp fderiv_coordinate_map b b)
    obtain ⟨l', -, -⟩ := ((h_le_7967 F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ height_bound_prod (compatible_field_embeddings_comp scaled_product_le j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', height_bound_prod, h_loc_511, exists_ad_nilpotent_eigenvector_of_row_pairings Φ i₁,
      exists_ad_nilpotent_eigenvector_of_row_pairings Φ i₂, ?_, hF.dual_field_algebra_property Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings Φ μ
  ·
    have h_exists_42 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[base_field] ℂ, BoundedPowerSeriesSum τ x (-z) ev := by
      have h := h_loc_14555
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨h_le_7084, hv₁⟩, ⟨h_le_7728, hv₂⟩⟩ := (dense_of_mem_residual (h_loc_14555.and h_exists_42)).nonempty
    set e : F →ₐ[base_field] ℂ := h_le_7084.comp j
    set e' : F →ₐ[base_field] ℂ := h_le_7728.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((h_loc_22745 F e).1 (e' y) fun σ hσ => by
      have h1 := h_loc_22547 σ e hσ
      rw [← hu₁] at h1
      have h2 : A.map_points ((σ : ℂ →ₐ[base_field] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[base_field] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact h_loc_2698 σ e' h2 y)
    let ι : F →ₐ[base_field] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id base_field F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id base_field F), exists_ad_nilpotent_eigenvector_of_row_pairings F (AlgHom.id base_field F), ?_⟩
    rw [← hneg]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings F ι

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
