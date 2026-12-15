import P.IsAlgebraicOfIntermediateFieldSubset_M57923

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.PolynomialSpans

open IntermediateField indexed_field_extension_principle

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def exists_finite_bihomogeneous_relations {W : Type} [Field W] (i : Ω →+* W) {n : ℕ} (p : Fin n → F →+* W) : Set W :=
  i '' (derivation_vanishes_on_generated_field Ω F : Set Ω) ∪ ⋃ l, p l '' (exists_universal_chart_overlap Ω F : Set F)

variable {Ω F}

theorem exp_bound_of_based_comparison (hK : NormalLevelSubgroup) (hU : Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) = ⊤) {g : ℕ}
    (hG : DifferentialCoordinateSystem Ω F g) (n : ℕ) :
    ∃ (W : Type) (_ : Field W) (_ : Algebra ℂ W) (_ : IsAlgClosed W) (i : Ω →ₐ[ℂ] W)
      (p : Fin n → F →+* W), (∀ l c, p l (algebraMap Ω F c) = i c) ∧
      Algebra.IsAlgebraic (adjoin ℂ (exists_finite_bihomogeneous_relations Ω F i.toRingHom p)) W ∧
      Algebra.trdeg ℂ W = (3 * g - 3 + n : ℕ) := by
  have := hG.has_100
  induction n with
  | zero =>
    refine ⟨Ω, inferInstance, inferInstance, hG.has_100.is_alg_closed, AlgHom.id ℂ Ω, Fin.elim0,
      fun l => l.elim0, ⟨fun x => ?_⟩, by simpa using hG.dim⟩
    have hle : derivation_vanishes_on_generated_field Ω F ≤ adjoin ℂ (exists_finite_bihomogeneous_relations Ω F (AlgHom.id ℂ Ω).toRingHom Fin.elim0) := by
      intro μ hμ
      exact subset_adjoin ℂ _ (Or.inl ⟨μ, hμ, rfl⟩)
    exact is_algebraic_of_intermediate_field_subset hle (hG.alg.isAlgebraic x)
  | succ n ih =>
    obtain ⟨W, _, _, hW, i, p, hc, halg, trace_bound_of_entry_bounds⟩ := ih
    obtain ⟨F', _, _, j, hj⟩ := hK.absolute_value_extension Ω F W i.toRingHom
    have h_loc_11649 : IsCurveFunctionField W F' := (hK.ext.1 Ω F W F' i.toRingHom j hj).1
    let _ : Algebra ℂ F' := ((algebraMap W F').comp (algebraMap ℂ W)).toAlgebra
    have : IsScalarTower ℂ W F' := .of_algebraMap_eq fun _ => rfl
    let W' := AlgebraicClosure F'
    let eA : W →ₐ[ℂ] W' := IsScalarTower.toAlgHom ℂ W W'
    let q : F →+* W' := (algebraMap F' W').comp j
    let p' : Fin (n + 1) → F →+* W' :=
      Fin.snoc (α := fun _ => F →+* W') (fun l => eA.toRingHom.comp (p l)) q
    have he : ∀ w, eA w = algebraMap F' W' (algebraMap W F' w) := fun w =>
      IsScalarTower.algebraMap_apply W F' W' w
    refine ⟨W', inferInstance, inferInstance, inferInstance, eA.comp i, p', ?_, ?_, ?_⟩
    · intro l c
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [p', Fin.snoc_last, q, RingHom.comp_apply, hj.comm, AlgHom.comp_apply, he]
        rfl
      · simp only [p', Fin.snoc_castSucc, RingHom.comp_apply, hc, AlgHom.comp_apply]
        rfl
    · set E' := adjoin ℂ (exists_finite_bihomogeneous_relations Ω F (eA.comp i).toRingHom p')
      have hsub : eA '' exists_finite_bihomogeneous_relations Ω F i.toRingHom p ⊆ exists_finite_bihomogeneous_relations Ω F (eA.comp i).toRingHom p' := by
        rintro _ ⟨w, hw | hw, rfl⟩
        · obtain ⟨μ, hμ, rfl⟩ := hw
          exact Or.inl ⟨μ, hμ, rfl⟩
        · obtain ⟨l, f, hf, rfl⟩ := Set.mem_iUnion.mp hw
          exact Or.inr (Set.mem_iUnion.mpr ⟨l.castSucc, f, hf, by simp [p']⟩)
      have h_loc_108 : ∀ w ∈ adjoin ℂ (exists_finite_bihomogeneous_relations Ω F i.toRingHom p), eA.toRingHom w ∈ E' := by
        intro w hw
        have hm : eA w ∈ (adjoin ℂ (exists_finite_bihomogeneous_relations Ω F i.toRingHom p)).map eA :=
          (IntermediateField.mem_map _).mpr ⟨w, hw, rfl⟩
        rw [IntermediateField.adjoin_map] at hm
        exact adjoin_le_iff.mpr (hsub.trans (subset_adjoin ℂ _)) hm
      let C := algebraicClosure E' W'
      have hW' : ∀ w : W, eA w ∈ C := fun w =>
        mem_algebraicClosure_iff.mpr (is_algebraic_map_of_maps_to eA.toRingHom h_loc_108 (halg.isAlgebraic w))
      have hq : ∀ f ∈ exists_universal_chart_overlap Ω F, q f ∈ C := fun f hf => by
        have : q f ∈ E' := subset_adjoin ℂ _
          (Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, f, hf, by simp [p']⟩))
        exact C.algebraMap_mem ⟨q f, this⟩
      have hF' : ∀ f : F, q f ∈ C := by
        intro f
        have hf : f ∈ Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) := hU ▸ Submodule.mem_top
        induction hf using Submodule.span_induction with
        | mem x hx => exact hq x hx
        | zero => rw [map_zero]; exact zero_mem C
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul a x _ hx =>
          rw [Algebra.smul_def, map_mul]
          refine mul_mem ?_ hx
          have ha : q (algebraMap Ω F a) = eA (i a) := by
            simp only [q, RingHom.comp_apply, hj.comm, he]
            rfl
          rw [ha]
          exact hW' _
      have szp_100 : ∀ y : F', algebraMap F' W' y ∈ C := by
        let T : IntermediateField W F' :=
          Subfield.toIntermediateField (C.toSubfield.comap (algebraMap F' W')) fun w => by
            change algebraMap F' W' (algebraMap W F' w) ∈ C
            rw [← he]
            exact hW' w
        have hT : adjoin W (Set.range j) ≤ T :=
          adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hF' f)
        rw [hj.gen] at hT
        intro y
        exact hT (IntermediateField.mem_top (x := y))
      constructor
      intro x
      let φ : F' →+* C := (algebraMap F' W').codRestrict C szp_100
      let _ : Algebra F' C := φ.toAlgebra
      have : IsScalarTower F' C W' := .of_algebraMap_eq fun _ => rfl
      have hx : IsAlgebraic C x :=
        (Algebra.IsAlgebraic.isAlgebraic (R := F') x).extendScalars φ.injective
      exact hx.restrictScalars E'
    · have h1 := trdeg_add_eq ℂ W (A := F')
      have h2 := trdeg_add_eq ℂ F' (A := W')
      rw [trdeg_eq_zero (R := F') (A := W'), add_zero] at h2
      rw [← h2, ← h1, trace_bound_of_entry_bounds, transcendence_degree_eq_one W F', show 3 * g - 3 + (n + 1) = 3 * g - 3 + n + 1 by omega,
        Nat.cast_succ]

theorem exists_subobject_reindexing (hK : NormalLevelSubgroup) (hU : Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) = ⊤) {g : ℕ}
    (hG : DifferentialCoordinateSystem Ω F g) (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), SubobjectReindexing Ω F g n K := by
  obtain ⟨W, _, _, _, i, p, hc, halg, trace_bound_of_entry_bounds⟩ := exp_bound_of_based_comparison hK hU hG n
  set E := adjoin ℂ (exists_finite_bihomogeneous_relations Ω F i.toRingHom p)
  have hi : ∀ μ : derivation_vanishes_on_generated_field Ω F, i μ ∈ E := fun μ => subset_adjoin ℂ _ (Or.inl ⟨μ, μ.2, rfl⟩)
  have hp : ∀ l (f : exists_universal_chart_overlap Ω F), p l f ∈ E := fun l f =>
    subset_adjoin ℂ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, f, f.2, rfl⟩))
  let i' : derivation_vanishes_on_generated_field Ω F →ₐ[ℂ] E := (i.comp (derivation_vanishes_on_generated_field Ω F).val).codRestrict E.toSubalgebra hi
  let p' : Fin n → exists_universal_chart_overlap Ω F →+* E := fun l =>
    ((p l).comp (exists_universal_chart_overlap Ω F).subtype).codRestrict E (hp l)
  refine ⟨E, inferInstance, inferInstance, i', p', fun l μ f hf => Subtype.ext ?_, ?_, ?_⟩
  · change p l f.1 = i μ.1
    rw [hf, hc]
  · rw [eq_top_iff, ← adjoin_preimage_eq_top (K := ℂ) (exists_finite_bihomogeneous_relations Ω F i.toRingHom p)]
    refine adjoin_le_iff.mpr ?_
    rintro ⟨x, hxE⟩ (hx | hx)
    · obtain ⟨μ, hμ, rfl⟩ := hx
      exact subset_adjoin ℂ _ (Or.inl ⟨⟨μ, hμ⟩, rfl⟩)
    · obtain ⟨l, f, hf, rfl⟩ := Set.mem_iUnion.mp hx
      exact subset_adjoin ℂ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨f, hf⟩, rfl⟩))
  · have : FaithfulSMul ℂ E :=
      (faithfulSMul_iff_algebraMap_injective ℂ E).mpr (algebraMap ℂ E).injective
    have h := trdeg_add_eq ℂ E (A := W)
    rw [trdeg_eq_zero (R := E) (A := W), add_zero, trace_bound_of_entry_bounds] at h
    exact h

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor.PolynomialSpans
