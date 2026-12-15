module

public import P.EvalSectionAtPoint_M88671

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial IntermediateField Corollaries_1.Curves_1

section h_arg_10045

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

private theorem map_top_rat_func_eq_adjoin_variable :
    (⊤ : IntermediateField k (RatFunc k)).map (IsScalarTower.toAlgHom k (RatFunc k) K) =
      k⟮algebraMap (RatFunc k) K RatFunc.X⟯ := by
  rw [← RatFunc.adjoin_X, adjoin_map, Set.image_singleton]
  rfl

private theorem algebra_map_mem_adjoin_of_generators (c : RatFunc k) :
    algebraMap (RatFunc k) K c ∈ k⟮algebraMap (RatFunc k) K RatFunc.X⟯ := by
  rw [← map_top_rat_func_eq_adjoin_variable]
  exact ⟨c, trivial, rfl⟩

private theorem finrank_eq_iterated_degree :
    Module.finrank k⟮algebraMap (RatFunc k) K RatFunc.X⟯ K = Module.finrank (RatFunc k) K := by
  let i : RatFunc k ≃ₐ[k] k⟮algebraMap (RatFunc k) K RatFunc.X⟯ :=
    topEquiv.symm.trans ((equivMap ⊤ (IsScalarTower.toAlgHom k (RatFunc k) K)).trans
      (equivOfEq map_top_rat_func_eq_adjoin_variable))
  refine (Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv (RingEquiv.refl K) ?_).symm
  ext c
  rfl

end h_arg_10045

theorem exists_integral_model : exists_integral_model_1 := by
  intro k _ G hG exists_weighted_homogeneous_monic_relation
  set G' := G.map (algebraMap k[X] (RatFunc k)) with h_arg_6178
  have hG' : Irreducible G' :=
    ((hG.isPrimitive exists_weighted_homogeneous_monic_relation.ne').irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc k)).mp hG
  have : Fact (Irreducible G') := ⟨hG'⟩
  set t := algebraMap (RatFunc k) (AdjoinRoot G') RatFunc.X
  have hcomp : (aeval t : k[X] →ₐ[k] AdjoinRoot G').toRingHom =
      (algebraMap (RatFunc k) (AdjoinRoot G')).comp (algebraMap k[X] (RatFunc k)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [IsScalarTower.algebraMap_apply k (RatFunc k) (AdjoinRoot G')]
    · simp [t, RatFunc.algebraMap_X]
  refine ⟨AdjoinRoot G', inferInstance, inferInstance, t, AdjoinRoot.root G', ?_⟩
  refine ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).mpr
    RatFunc.transcendental_X, ?_, ?_, exists_weighted_homogeneous_monic_relation, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    have hy : AdjoinRoot.root G' ∈ k⟮t, AdjoinRoot.root G'⟯ :=
      subset_adjoin k {t, AdjoinRoot.root G'} (Set.mem_insert_of_mem t (Set.mem_singleton _))
    have hle : k⟮t⟯ ≤ k⟮t, AdjoinRoot.root G'⟯ :=
      adjoin.mono k {t} {t, AdjoinRoot.root G'} (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    exact mul_mem (hle (algebra_map_mem_adjoin_of_generators (p.coeff i))) (pow_mem hy i)
  · rw [hcomp, ← eval₂_map, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root G'
  · rw [finrank_eq_iterated_degree, (AdjoinRoot.powerBasis hG'.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, h_arg_6178,
      natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (RatFunc k))]

end Corollaries_1.ArithmeticHeights_1
