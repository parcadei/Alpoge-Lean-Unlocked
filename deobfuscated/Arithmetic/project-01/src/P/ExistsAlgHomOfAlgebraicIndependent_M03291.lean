module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open scoped NNReal Cardinal

namespace TranscendenceFamilies

theorem exists_siegel_vector (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
    ∃ t : Fin g → ℂ, AlgebraicIndependent K t := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.mp hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) ℂ := hx.isAlgebraic
    have hA : #(Algebra.adjoin K (Set.range x)) ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact Cardinal.mk_le_aleph0
      · exact Cardinal.mk_le_aleph0
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range x)) ℂ).trans
      (max_le hA le_rfl)
    exact not_countable_complex (Cardinal.mk_le_aleph0_iff.mp (by simpa using hC)).to_set
  let e : Fin g ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

variable {F : Type} [Field F] [Algebra base_field F] [Algebra base_field ℂ] {g : ℕ}

theorem exists_alg_hom_of_algebraic_independent {T : Fin g → F} (hT : Dua_100 base_field T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent base_field t) : ∃ a : F →ₐ[base_field] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin base_field (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin base_field (Set.range T) →ₐ[base_field] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := base_field) (L := IntermediateField.adjoin base_field (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin base_field (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) base_field) (FractionRing (MvPolynomial (Fin g) base_field)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin base_field (Set.range T)) a ⟨T i, hTi⟩ = t i)

end TranscendenceFamilies

theorem valuation_extension_of_witt_homogeneity : WittHomogeneityHypotheses → exists_complex_valuation_extension_1 → dedekind_lattice_condition_2 := by
  intro k extend _ F _ _ s v g T B w hT hB hw h_mem_1474
  obtain ⟨t, ht⟩ := TranscendenceFamilies.exists_siegel_vector B g
  obtain ⟨a, ha⟩ := TranscendenceFamilies.exists_alg_hom_of_algebraic_independent hT.frame.basis
    (ht.restrictScalars (algebraMap base_field B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin base_field (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin base_field (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : intermediate_field_valuation_condition_39.compatible_field_embeddings a B.val := fun n x hx =>
    k.intermediate_field_integral_condition base_field F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, height_bound_prod⟩ := (k.valuation_measure_criterion_1 F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.valuation_measure_criterion_1 F B).2 ℂ a B.val).2.2 Φ i₁ i₂ height_bound_prod hdis
  have hu : valuation_compatible s (map_of_equiv_add_smul w B.val) := ⟨fun c => by simpa using hw c, fun y => h_mem_1474 y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.valuation_field_algebra_1 F B Φ i₁ i₂ s g v (map_of_equiv_add_smul w B.val) height_bound_prod ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end w_arith.AbelianHeights_1.RelativeForm_1
