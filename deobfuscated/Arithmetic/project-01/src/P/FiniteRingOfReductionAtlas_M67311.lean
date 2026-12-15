import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsNonzeroMinorAndLargerVanish_M03857

open MvPolynomial Matrix IsLocalRing

namespace ProjectiveVarieties_1

open HomogeneousDerivations in
theorem finite_ring_of_reduction_atlas : ReductionAndAtlasHypotheses → exists_unit_derivation_minor_1 := by
  intro o N n a b e d A O J _ _ _ _ φ G γ l x hG can x1 z
  have ev : ∀ f : is_polynomial_map N A, residue O (eval₂ φ x f) = eval₂ ((residue O).comp φ) (residue O ∘ x) f := eval₂_comp_left _ φ x
  have un : ∀ f : is_polynomial_map N A, eval₂ ((residue O).comp φ) (residue O ∘ x) f ≠ 0 → IsUnit (eval₂ φ x f) := fun f h =>
    (residue_ne_zero_iff_isUnit _).1 ((ev f).trans_ne h)
  have mixed_anticommutator_eq_scaled_delta : (residue O ∘ x) l = 1 := (congrArg (residue O) x1).trans (map_one _)
  have g := (o.gen N A J G).1 _ ((residue O).comp φ) (residue O ∘ x)
  have on := g.1.2 ⟨fun h => one_ne_zero (mixed_anticommutator_eq_scaled_delta.symm.trans (congrFun h l)), fun j => by rw [← ev, z, map_zero]⟩
  obtain ⟨w, c, li, sp, c0, val⟩ := can.2 _ _ _ on.1 on.2
  obtain ⟨S, hS⟩ := exists_independent_test_columns li (sp.symm.subset (point_mem_tangent_of_generators o.gen hG on)) (mixed_anticommutator_eq_scaled_delta.trans_ne one_ne_zero)
  obtain ⟨ι, κ, h, r⟩ := exists_complementary_rank_minor hS (fun j i => eval₂ ((residue O).comp φ) (residue O ∘ x) (pderiv i (G j))) fun y h =>
    sp.symm.subset (((g.2 on).1 y).2 h)
  refine ⟨S, ι, κ, un _ ((val l _).trans_ne ?_), un _ ((RingHom.map_det (eval₂Hom ((residue O).comp φ) (residue O ∘ x)) _).trans_ne h),
    fun i => (r i).trans ?_⟩
  · rw [mixed_anticommutator_eq_scaled_delta, one_pow, mul_one]
    exact mul_ne_zero c0 (Finset.prod_ne_zero_iff.2 fun _ _ => hS)
  · rw [Fin.range_cons, Set.mem_insert_iff, not_or]

end ProjectiveVarieties_1
