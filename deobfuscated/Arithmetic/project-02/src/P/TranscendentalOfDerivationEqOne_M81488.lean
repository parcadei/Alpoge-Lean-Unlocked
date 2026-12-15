import P.SubmoduleLimitModel_M79422

noncomputable section
namespace w_arith.EffectiveForm_1.GeneratorIndependence
open IntermediateFieldIndependence_2 IntermediateField
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)

omit [IsCurveFunctionField k K] in
theorem linear_independent_pow_of_transcendental {x : K} (hx : Transcendental k x) : LinearIndependent k (fun i : ℕ => x ^ i) := by
  have hinj : Function.Injective (Polynomial.aeval x : Polynomial k →ₐ[k] K) :=
    (transcendental_iff_injective).mp hx
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x : Polynomial k →ₐ[k] K).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  funext i
  simp [Polynomial.coe_basisMonomials]

theorem transcendental_of_derivation_eq_one {x : K} (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  intro halg
  haveI : IsAlgClosed k := (inferInstance : IsCurveFunctionField k K).is_alg_closed
  have hi : IsIntegral k x := halg.isIntegral
  have h1 : (minpoly k x).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact hx c hc.symm

include L in
theorem linear_independent_pow_mul_pow {x y : K} (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) :
    LinearIndependent k
      (fun p : ℕ × Fin (Module.finrank k⟮x⟯ K) => x ^ p.1 * y ^ (p.2 : ℕ)) := by
  haveI hfin : FiniteDimensional k⟮x⟯ K := (L.divisor_degree_1 k K x hxc).1
  have hy : IsIntegral k⟮x⟯ y := IsIntegral.of_finite k⟮x⟯ y
  have h_mem_1482 : (k⟮x⟯)⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact htop
  have hN : Module.finrank k⟮x⟯ K = (minpoly k⟮x⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hy, h_mem_1482, IntermediateField.finrank_top']
  have hc : LinearIndependent k⟮x⟯
      (fun b : Fin (Module.finrank k⟮x⟯ K) => y ^ (b : ℕ)) := by
    have := linearIndependent_pow (K := k⟮x⟯) y
    rw [← hN] at this
    exact this
  have hb : LinearIndependent k (fun i : ℕ => (AdjoinSimple.gen k x) ^ i) := by
    apply LinearIndependent.of_comp (IntermediateField.val k⟮x⟯).toLinearMap
    convert linear_independent_pow_of_transcendental (transcendental_of_derivation_eq_one hxc) using 1
    funext i; simp
  have := linearIndependent_smul hb hc
  convert this using 1
  funext p
  simp [Algebra.smul_def]

end w_arith.EffectiveForm_1.GeneratorIndependence
