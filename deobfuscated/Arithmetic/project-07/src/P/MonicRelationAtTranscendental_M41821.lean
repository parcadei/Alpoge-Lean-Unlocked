module
public import P.DedekindDomainExtensionCondition_M78959

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition
open Polynomial IntermediateField

namespace curve_genus_shift_condition

theorem translation_comp_injective (a : ℚ) : Function.Injective (compRingHom (X + C a) : ℚ[X] →+* ℚ[X]) := by
  intro p q h
  have h' := congrArg (fun r : ℚ[X] => r.comp (X - C a)) h
  simpa [comp_assoc, sub_add_cancel] using h'

theorem nat_degree_comp_add_const (G : ℚ[X][X]) (a b : ℚ) : (shift G a b).natDegree = G.natDegree := by
  unfold shift
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map_eq_of_injective (translation_comp_injective a)]

variable {K : Type} [Field K] [Algebra ℚ K]

theorem monic_relation_at_transcendental {t : K} (ht : Transcendental ℚ t) (a : ℚ) :
    Transcendental ℚ (t - algebraMap ℚ K a) := by
  intro h
  apply ht
  simpa using h.add (isAlgebraic_algebraMap (A := K) a)

theorem adjoin_sub_rat (t : K) (a : ℚ) : ℚ⟮t - algebraMap ℚ K a⟯ = ℚ⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self ℚ t) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self ℚ (t - algebraMap ℚ K a)) (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a⟯ a)
    simpa using this

theorem adjoin_pair_sub_rat (t y : K) (a b : ℚ) :
    ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ = ℚ⟮t, y⟯ := by
  apply le_antisymm
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert t {y})) (IntermediateField.algebraMap_mem _ a),
      sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert_of_mem t rfl)) (IntermediateField.algebraMap_mem _ b)⟩
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert _ _))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ a)
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert_of_mem _ rfl))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ b)

theorem eval_shift_cancel (G : ℚ[X][X]) (t y : K) (a b : ℚ) :
    (shift G a b).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom (y - algebraMap ℚ K b) =
      G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  unfold shift
  rw [eval₂_comp, eval₂_map]
  have hy : (X + C (C b) : ℚ[X][X]).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom
      (y - algebraMap ℚ K b) = y := by simp
  have hf : ((aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom.comp (compRingHom (X + C a))) =
      (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext
    · simp
    · simp
  rw [hy, hf]

theorem integral_projective_family_shift {G : ℚ[X][X]} {t y : K} (h : Corollaries_1.Curves_1.IntegralProjectiveFamily G t y) (a b : ℚ) :
    Corollaries_1.Curves_1.IntegralProjectiveFamily (shift G a b) (t - algebraMap ℚ K a) (y - algebraMap ℚ K b) where
  transcendental := monic_relation_at_transcendental h.transcendental a
  adjoin_eq := (adjoin_pair_sub_rat t y a b).trans h.adjoin_eq
  root := (eval_shift_cancel G t y a b).trans h.root
  natDegree_pos := (nat_degree_comp_add_const G a b).symm ▸ h.natDegree_pos
  natDegree_eq := by rw [nat_degree_comp_add_const, h.natDegree_eq, adjoin_sub_rat]

end curve_genus_shift_condition

open curve_genus_shift_condition in
theorem matrix_polynomial_spec : curve_genus_shift_condition := by
  rintro G a b g ⟨K, _, _, t, y, hm, hc, hg⟩
  exact ⟨K, _, _, _, _, integral_projective_family_shift hm a b, hc, hg⟩

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
