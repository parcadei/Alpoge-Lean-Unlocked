module
public import P.LocalFactorCongruence_M33268
public import P.AnalyticGroupCoordinatesAtOne_M09964
public import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S]

def polynomial_pair_coefficient (n : ℕ) (G P : R[X]) : R := ∑ j ∈ Finset.range n, ((P * X ^ j) %ₘ G).coeff j

def bivariate_auxiliary_univariate_polynomial (n m : ℕ) (G : R[X][Y]) (π : R[X]) (P : R[X][Y]) : R[X] :=
  polynomial_pair_coefficient m (π.map C - C X) ((polynomial_pair_coefficient n G P).map C)

private theorem monic_map_sub_x {m : ℕ} (hm : 0 < m) {π : R[X]} (hπ : coeff_eq_one_and_nat_degree_le m π) :
    (π.map C - C X : R[X][X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact monic_of_subsingleton _
  refine (hπ.monic_of_monic_specializations.map C).sub_of_left ?_
  rw [degree_C X_ne_zero, degree_map_eq_of_injective C_injective, degree_eq_natDegree hπ.monic_of_monic_specializations.ne_zero,
    hπ.nat_degree_eq]
  exact_mod_cast hm

theorem map_monic_reduction (f : R →+* S) (n : ℕ) {G : R[X]} (hG : G.Monic) (P : R[X]) :
    polynomial_pair_coefficient n (G.map f) (P.map f) = f (polynomial_pair_coefficient n G P) := by
  simp only [polynomial_pair_coefficient, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_map, map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem map_adjoin_polynomial (f : R →+* S) {n m : ℕ} (hm : 0 < m) {G : R[X][Y]} (hG : G.Monic) {π : R[X]}
    (hπ : coeff_eq_one_and_nat_degree_le m π) (P : R[X][Y]) :
    bivariate_auxiliary_univariate_polynomial n m (G.map (mapRingHom f)) (π.map f) (P.map (mapRingHom f)) = (bivariate_auxiliary_univariate_polynomial n m G π P).map f := by
  unfold bivariate_auxiliary_univariate_polynomial
  have e1 : ((π.map f).map C - C X : S[X][X]) = (π.map C - C X).map (mapRingHom f) := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, map_C, coe_mapRingHom, Polynomial.map_X,
      mapRingHom_comp_C]
  have e2 : ((mapRingHom f) (polynomial_pair_coefficient n G P)).map C = ((polynomial_pair_coefficient n G P).map C).map (mapRingHom f) := by
    rw [Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, Polynomial.map_map]
  rw [map_monic_reduction (mapRingHom f) n hG P, e1, e2, map_monic_reduction (mapRingHom f) m (monic_map_sub_x hm hπ),
    coe_mapRingHom]

theorem trace_aeval_power_basis {k K : Type} [Field k] [Field K] [Algebra k K] (pb : PowerBasis k K) (P : k[X]) :
    Algebra.trace k K (aeval pb.gen P) = polynomial_pair_coefficient pb.dim (minpoly k pb.gen) P := by
  classical
  have h_monic_17 := minpoly.monic pb.isIntegral_gen
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace, polynomial_pair_coefficient, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).natDegree < pb.dim := by
    exact (natDegree_modByMonic_lt _ h_monic_17 (minpoly.ne_one _ _)).trans_eq pb.natDegree_minpoly
  have hsum : aeval pb.gen P * pb.basis j =
      ∑ i : Fin pb.dim, ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.basis i := by
    have e : aeval pb.gen P * pb.gen ^ (j : ℕ) = aeval pb.gen ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen) := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), map_mul, map_pow, aeval_X]
    simp only [pb.coe_basis]
    rw [e, aeval_eq_sum_range' hlt,
      Fin.sum_univ_eq_sum_range (fun i => ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.gen ^ i)]
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hsum, Basis.repr_sum_self]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {x y : K} {G : k[X][Y]} {n m : ℕ} {π : k[X]}

theorem PlaneFunctionFieldPresentation.transcendental_aeval_of_positive_degree (h : PlaneFunctionFieldPresentation x y G) (hm : 0 < m) (hπ : coeff_eq_one_and_nat_degree_le m π) :
    Transcendental k (aeval x π) :=
  h.transcendental.aeval π (by rw [hπ.nat_degree_eq]; omega) (by rw [hπ.monic_of_monic_specializations.leadingCoeff]; exact one_mem _)

private theorem map_generic_polynomial_sub_variable (x : K) (π : k[X]) :
    (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom =
      π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π)) := by
  rw [Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · simp

private theorem aeval_sub_adjoined_value_eq_zero (x : K) (π : k[X]) :
    aeval x (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) = 0 := by
  rw [map_sub, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen, sub_self]

private theorem irreducible_map_sub_generator (hx : Transcendental k x) (hm : 0 < m) (hπ : coeff_eq_one_and_nat_degree_le m π) :
    Irreducible (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) := by
  set f : RatFunc k := algebraMap k[X] (RatFunc k) π with hf
  have hfC : ¬∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, ← RatFunc.algebraMap_C] at hc
    have := congrArg natDegree (IsFractionRing.injective k[X] (RatFunc k) hc)
    rw [natDegree_C, hπ.nat_degree_eq] at this
    omega
  let ι : RatFunc k →ₐ[k] K := (k⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hι : ι f = aeval x π := by
    simp [ι, hf, RatFunc.algEquivOfTranscendental_algebraMap]
  have is_unit_of_matrix_base_change : k⟮f⟯.map ι = k⟮aeval x π⟯ := by
    rw [adjoin_map, Set.image_singleton, hι]
  let φ : k⟮f⟯ ≃ₐ[k] k⟮aeval x π⟯ := (equivMap k⟮f⟯ ι).trans (equivOfEq is_unit_of_matrix_base_change)
  have hφ : ∀ u, (φ u : K) = ι u := fun u => rfl
  have hirr := (MulEquiv.irreducible_iff (mapEquiv φ.toRingEquiv).toMulEquiv).2 (f.irreducible_minpolyX hfC)
  have hnum : f.num = π := by rw [hf, RatFunc.num_algebraMap]
  have hden : f.denom = 1 := by rw [hf, RatFunc.denom_algebraMap]
  convert hirr using 1
  rw [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, mapEquiv_apply, RatFunc.minpolyX, hnum, hden,
    Polynomial.map_one, mul_one, Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · ext
    simp [hφ, ← hι]

private theorem minpoly_over_adjoined_value (hx : Transcendental k x) (hm : 0 < m) (hπ : coeff_eq_one_and_nat_degree_le m π) :
    minpoly k⟮aeval x π⟯ x = (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
  have h_monic_17 := (monic_map_sub_x hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [map_generic_polynomial_sub_variable] at h_monic_17 ⊢
  exact (minpoly.eq_of_irreducible_of_monic (irreducible_map_sub_generator hx hm hπ) (aeval_sub_adjoined_value_eq_zero x π) h_monic_17).symm

private theorem integral_over_adjoined_polynomial_value (hm : 0 < m) (hπ : coeff_eq_one_and_nat_degree_le m π) : IsIntegral k⟮aeval x π⟯ x := by
  have h_monic_17 := (monic_map_sub_x hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [map_generic_polynomial_sub_variable] at h_monic_17
  exact ⟨_, h_monic_17, by rw [← aeval_def]; exact aeval_sub_adjoined_value_eq_zero x π⟩

private theorem finrank_adjoin_polynomial_value (hx : Transcendental k x) (hm : 0 < m) (hπ : coeff_eq_one_and_nat_degree_le m π) :
    finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ = m := by
  rw [adjoin.finrank (integral_over_adjoined_polynomial_value hm hπ), minpoly_over_adjoined_value hx hm hπ,
    (monic_map_sub_x hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.nat_degree_eq]

private theorem restrict_adjoin_eval_eq_adjoin (x : K) (π : k[X]) :
    (k⟮aeval x π⟯⟮x⟯).restrictScalars k = k⟮x⟯ := by
  rw [adjoin_simple_adjoin_simple]
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.subset_insert _ _))
  rintro _ (rfl | rfl)
  · rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  · exact mem_adjoin_simple_self k _

private def adjoin_polynomial_value_equiv (x : K) (π : k[X]) : k⟮x⟯ ≃+* k⟮aeval x π⟯⟮x⟯ :=
  have hmem : ∀ a : K, a ∈ k⟮x⟯ ↔ a ∈ k⟮aeval x π⟯⟮x⟯ := fun a => by
    rw [← restrict_adjoin_eval_eq_adjoin x π, mem_restrictScalars]
  { toFun := fun a => ⟨a, (hmem a).1 a.2⟩
    invFun := fun b => ⟨b, (hmem b).2 b.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp) }

private theorem PlaneFunctionFieldPresentation.iterated_aeval_eq_aeval (h : PlaneFunctionFieldPresentation x y G) (P : k[X][Y]) :
    Algebra.trace k⟮x⟯ K (aevalAeval x y P) = aeval (AdjoinSimple.gen k x) (polynomial_pair_coefficient G.natDegree G P) := by
  obtain ⟨pb, hgen, hdim⟩ := h.exists_power_basis_bounded_generator
  rw [← aeval_adjoin_generator, ← hgen, trace_aeval_power_basis, hgen, h.monic_relation_over_simple_extension, hdim, map_monic_reduction _ _ h.monic]
  rfl

private theorem PlaneFunctionFieldPresentation.finrank_iterated_adjoin (h : PlaneFunctionFieldPresentation x y G) (hn : coeff_eq_one_and_nat_degree_le n G) :
    finrank k⟮aeval x π⟯⟮x⟯ K = n := by
  rw [← Algebra.finrank_eq_of_equiv_equiv (adjoin_polynomial_value_equiv x π) (RingEquiv.refl K) (by ext; rfl),
    ← h.natDegree_eq, hn.nat_degree_eq]

theorem PlaneFunctionFieldPresentation.finrank_over_polynomial_value (h : PlaneFunctionFieldPresentation x y G) (hn : coeff_eq_one_and_nat_degree_le n G) (form_nonneg_of_mem : 0 < n) (hm : 0 < m)
    (hπ : coeff_eq_one_and_nat_degree_le m π) : finrank k⟮aeval x π⟯ K = n * m := by
  have hE := h.finrank_iterated_adjoin (π := π) hn
  rw [← Module.finrank_mul_finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ K, finrank_adjoin_polynomial_value h.transcendental hm hπ,
    hE, mul_comm]

theorem PlaneFunctionFieldPresentation.trace_aeval_eq_aeval_trace (h : PlaneFunctionFieldPresentation x y G) (hn : coeff_eq_one_and_nat_degree_le n G) (form_nonneg_of_mem : 0 < n) (hm : 0 < m)
    (hπ : coeff_eq_one_and_nat_degree_le m π) (P : k[X][Y]) :
    algebraMap k⟮aeval x π⟯ K (Algebra.trace k⟮aeval x π⟯ K (aevalAeval x y P)) =
      aeval (aeval x π) (bivariate_auxiliary_univariate_polynomial n m G π P) := by
  have hint := integral_over_adjoined_polynomial_value (x := x) hm hπ
  have := adjoin.finiteDimensional hint
  have hE := h.finrank_iterated_adjoin (π := π) hn
  have : FiniteDimensional k⟮aeval x π⟯⟮x⟯ K := Module.finite_of_finrank_pos (by rw [hE]; exact form_nonneg_of_mem)
  set Q := polynomial_pair_coefficient n G P
  have : Module.Free k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free k⟮aeval x π⟯⟮x⟯ K := Module.Free.of_divisionRing _ _
  have combine_arithmetic_bounds : Algebra.trace k⟮aeval x π⟯⟮x⟯ K (aevalAeval x y P) =
      aeval (AdjoinSimple.gen k⟮aeval x π⟯ x) (Q.map (algebraMap k k⟮aeval x π⟯)) := by
    apply (algebraMap k⟮aeval x π⟯⟮x⟯ K).injective
    rw [Algebra.trace_eq_of_equiv_equiv (adjoin_polynomial_value_equiv x π).symm (RingEquiv.refl K) (by ext; rfl),
      RingEquiv.symm_symm, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_map_algebraMap]
    change algebraMap k⟮x⟯ K _ = _
    rw [RingEquiv.refl_apply, h.iterated_aeval_eq_aeval, hn.nat_degree_eq, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hQ : Q.map (algebraMap k k⟮aeval x π⟯) = (Q.map C).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    simp
  have hpb := trace_aeval_power_basis (adjoin.powerBasis hint) (Q.map (algebraMap k k⟮aeval x π⟯))
  rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, minpoly_over_adjoined_value h.transcendental hm hπ,
    (monic_map_sub_x hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.nat_degree_eq, hQ, map_monic_reduction _ _ (monic_map_sub_x hm hπ)] at hpb
  rw [← Algebra.trace_trace (S := k⟮aeval x π⟯⟮x⟯), combine_arithmetic_bounds, hQ, hpb, ← AdjoinSimple.algebraMap_gen k (aeval x π),
    aeval_algebraMap_apply]
  rfl

end w_arith.scalar_extension_condition_1
