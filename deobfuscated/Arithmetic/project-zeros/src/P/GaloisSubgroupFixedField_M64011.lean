module

public import P.CharacterOrder_M51632
public import P.RankPreservingEvaluationBound_M62316
public import P.IdealGaloisPairsAtPrime_M29016
public import P.GaloisEmbeddingApply_M18694
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound.FieldDifferentials

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem galois_subgroup_fixed_field (K' : Subgroup Gal(M/ℚ)) :
    distinguished_galois_subgroup (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem trivial_subgroup_character_eq {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    subgroup_character_value_1 H (1 : H →* ℂˣ) = subgroup_character_value_1 H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem exists_embedding_and_conjugation {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem trivial_character_series_reduction (hR : dirichlet_series_condition_1) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (galois_series (subgroup_character_value_1 K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (subgroup_character_value_1 K' (1 : K' →* ℂˣ) 1 + subgroup_character_value_1 K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (subgroup_character_value_1 K' (1 : K' →* ℂˣ) 1 - subgroup_character_value_1 K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := galois_subgroup_fixed_field K'
  have hind : subgroup_character_value_1 K' (1 : K' →* ℂˣ) = induced_function_condition (distinguished_galois_subgroup (IntermediateField.fixedField K') M)
      (subgroup_character_sum (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← trivial_subgroup_character_eq hsub]
    funext g
    simp only [subgroup_character_value_1, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have h_loc_17422 : c.real_places.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v wed_100
    obtain ⟨φ', τ', hφ', hτ'⟩ := exists_embedding_and_conjugation (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 wed_100 (MonoidHom.one_apply τ')
  have hch : subgroup_character_value_1 (distinguished_galois_subgroup (IntermediateField.fixedField K') M)
      (restrict_galois_character_1 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        subgroup_character_value_1 K' (1 : K' →* ℂˣ) := by
    rw [show restrict_galois_character_1 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact trivial_subgroup_character_eq hsub
  obtain ⟨g1, g2⟩ := FiniteModularConfigurations.archimedean_place_count (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [h_loc_17422, Nat.sub_zero, hch] at g1
  rw [h_loc_17422, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, FiniteModularConfigurations.galois_series_of_one_lt_re _ hs, FiniteModularConfigurations.exp_galois_series_one_eq_dedekind_zeta hs]

end ExtendedRiemannHypothesis_1.ideal_growth_bound.FieldDifferentials
