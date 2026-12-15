module
public import P.PlaneInterpolationBound_M82382
public import P.FgAdjoinAndIsTranscendenceBasis_M25435

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {G : R[X][Y]}

theorem outer_coeff_map (n : ℕ) (G : R[X][Y]) (f : R →+* S) :
    outer_coeff n (G.map (mapRingHom f)) = (outer_coeff n G).map f := by
  rw [outer_coeff, outer_coeff, derivative_map, resultant_map_map, coe_mapRingHom]

theorem nat_degree_outer_coeff_le (hG : ∀ j, (G.coeff j).natDegree ≤ n) :
    (outer_coeff n G).natDegree ≤ 2 * n ^ 2 := by
  have hM : ∀ i j, (sylvester G (derivative G) n (n - 1) i j).natDegree ≤ n := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [coeff_derivative, ← Nat.cast_succ]
        exact natDegree_mul_le.trans (by simpa using hG _)
      · simp
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hG _
      · simp
  rw [outer_coeff, resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R[X], smul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ n fun i _ => hM _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (n + (n - 1)) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
    _ = 2 * n ^ 2 := by ring

theorem exists_bezout_outer_coeff (hn : 0 < n) (hG : G.natDegree ≤ n) :
    ∃ U V : R[X][Y], G * U + derivative G * V = C (outer_coeff n G) := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) hG
    ((natDegree_derivative_le G).trans (Nat.sub_le_sub_right hG 1)) (Or.inl hn.ne')
  exact ⟨p, q, h⟩

end

theorem polynomial_transform_monic_degree_dvd {F : Type} [Field F] {r : ℕ} {N : F[X]} (hN : N ≠ 0) (hr : N.natDegree ≤ r) :
    (indexed_polynomial_transform r N).Monic ∧ (indexed_polynomial_transform r N).natDegree = r ∧ N ∣ indexed_polynomial_transform r N := by
  have hm : (N * C N.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hN
  have hd : (N * C N.leadingCoeff⁻¹).natDegree = N.natDegree :=
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hN))
  unfold indexed_polynomial_transform
  refine ⟨(monic_X_pow _).mul hm, ?_, dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, hd]
  omega

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem PlaneFunctionFieldPresentation.outer_coeff_nat_degree_ne_zero (h : PlaneFunctionFieldPresentation x y G) (hx : valuation_tuple_condition k x) :
    outer_coeff G.natDegree G ≠ 0 := by
  have stable_subspace_of_commuting_span := h.monic_relation_over_simple_extension
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' : aeval x p = 0 := by
      rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
      simpa using congrArg (algebraMap k⟮x⟯ L) hp
    exact (injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 h.transcendental) p hp'
  generalize (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom = φ at stable_subspace_of_commuting_span hinj
  have hfm : (G.map φ).Monic := h.monic.map φ
  have exists_weighted_homogeneous_monic_relation : (G.map φ).natDegree = G.natDegree := h.monic.natDegree_map φ
  have hsep : IsCoprime (G.map φ) (derivative (G.map φ)) := by
    rw [← stable_subspace_of_commuting_span]
    have := hx.2
    exact Algebra.IsSeparable.isSeparable k⟮x⟯ y
  intro h0
  have hres : resultant (G.map φ) (derivative (G.map φ)) G.natDegree (G.natDegree - 1) = 0 := by
    rw [derivative_map, resultant_map_map, ← outer_coeff, h0, map_zero]
  obtain ⟨j, hj⟩ : ∃ j, G.natDegree - 1 = (derivative (G.map φ)).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' (exists_weighted_homogeneous_monic_relation ▸ natDegree_derivative_le (G.map φ))).symm⟩
  have hc : (G.map φ).coeff G.natDegree = 1 := by rw [← exists_weighted_homogeneous_monic_relation]; exact hfm.coeff_natDegree
  rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, hc, one_pow, one_mul] at hres
  exact resultant_ne_zero _ _ hsep (by rwa [exists_weighted_homogeneous_monic_relation])

theorem PlaneFunctionFieldPresentation.iterated_derivative_bound_of_unit_leading (h : PlaneFunctionFieldPresentation x y G) {P : PadicComplexValuation k L} (hx : P.1 x ≤ 1)
    (hN : P.1 (aeval x (outer_coeff G.natDegree G)) = 1) : iterated_derivative_bound x y G P := by
  obtain ⟨U, V, hUV⟩ := exists_bezout_outer_coeff (G := G) h.nat_degree_pos_of_irreducible_dvd_monic le_rfl
  have hy := valuation_le_one_of_monic P h.monic h.aeval_eq_zero hx
  have hUV' := congrArg (aevalAeval x y) hUV
  rw [map_add, map_mul, map_mul, h.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  refine ⟨hx, le_antisymm (bivariate_evaluation_valuation_le_one P hx hy _) ?_⟩
  calc 1 = P.1 (aevalAeval x y (derivative G)) * P.1 (aevalAeval x y V) := by
        rw [← map_mul, hUV', hN]
    _ ≤ P.1 (aevalAeval x y (derivative G)) :=
        mul_le_of_le_one_right' (bivariate_evaluation_valuation_le_one P hx hy V)

end w_arith.scalar_extension_condition_1
