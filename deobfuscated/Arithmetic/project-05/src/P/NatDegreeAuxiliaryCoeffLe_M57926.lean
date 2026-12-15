module
public import P.IsDedekindBound_M41487

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

private def coeff_auxiliary_monomial (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) : ℤ[X] :=
  ∑ i : Fin (B + 1), C ((v i : ℤ)) * X ^ (i : ℕ)

private theorem nat_degree_auxiliary_coeff_le (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) :
    (coeff_auxiliary_monomial B v).natDegree ≤ B :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

private theorem exists_coeff_vector_of_bounded_polynomial {B : ℕ} {f : ℤ[X]} (hf : genus_polynomial_condition_1 B f) :
    ∃ v, coeff_auxiliary_monomial B v = f := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := hf
  refine ⟨fun i => ⟨f.coeff i, Finset.mem_Icc.mpr (abs_le.mp (hcoeff i))⟩, ?_⟩
  rw [coeff_auxiliary_monomial]
  conv_rhs =>
    rw [as_sum_range' f (B + 1) (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation)]
    simp only [← C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (B + 1)

private theorem card_bounded_coeff_vectors (B : ℕ) :
    Fintype.card (Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) = (2 * B + 1) ^ (B + 1) := by
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

private theorem mem_roots_of_map_eq_constant_mul_minpoly {F : Type} [Field F] [NumberField F] {x : F} {f : ℤ[X]}
    {c : ℚ} (hc : c ≠ 0) (hf : f.map (Int.castRingHom ℚ) = C c * minpoly ℚ x) :
    x ∈ (f.map (Int.castRingHom F)).roots := by
  have stable_subspace_of_commuting_span : minpoly ℚ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.mpr hc) stable_subspace_of_commuting_span (by simpa using hf.symm)
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr eq_zero_of_rat_mul_integral), IsRoot,
    ← algebraMap_int_eq, eval_map_algebraMap, ← aeval_map_algebraMap ℚ, algebraMap_int_eq, hf]
  simp

theorem continuous_derivative_exists : has_continuous_derivative := by
  classical
  intro G G' hL hM g F _ _ hF
  have hG := hL.1
  set B := G g
  set T : Finset F := Finset.univ.biUnion fun v =>
    ((coeff_auxiliary_monomial B v).map (Int.castRingHom F)).roots.toFinset
  have hsub : {x : F | ht x ≤ g} ⊆ T := by
    intro x hx
    obtain ⟨f, c, hc, hfB, hf⟩ := hM g F x hF (by exact_mod_cast hx)
    obtain ⟨v, rfl⟩ := exists_coeff_vector_of_bounded_polynomial hfB
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Multiset.mem_toFinset.mpr (mem_roots_of_map_eq_constant_mul_minpoly hc hf)⟩
  have hT : T.card ≤ (2 * B + 1) ^ (B + 1) * B := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← card_bounded_coeff_vectors, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (nat_degree_auxiliary_coeff_le B v)))
  have hB : B ≤ G^[1] g := hG.apply_le_iterate_succ (i := 0) le_rfl
  have h₂ : 2 ≤ G^[1] g := le_trans (Nat.le_add_left 2 g) (hG.add_two_le_majorant_1 g)
  have h_le_3812 : 2 * B ≤ G^[2] g := hG.mat_101 h₂ hB
  have h₁ : 1 ≤ G^[2] g := hG.up (i := 1) (by omega) (by norm_num)
  have hbase : 2 * B + 1 ≤ G^[3] g := hG.lev_100 h_le_3812 h₁
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : B + 1 ≤ G^[3] g := hG.lev_100 (hG.up hB (by norm_num)) h₁
  have ten_101 : (2 * B + 1) ^ (B + 1) ≤ G^[4] g := hG.pow_le_span_bounded_monomials hbase parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hN : (2 * B + 1) ^ (B + 1) * B ≤ G' g :=
    hL.le (hG.mat_101 ten_101 (hG.up hB (by norm_num))) (by norm_num)
  calc {x : F | ht x ≤ g}.encard ≤ (T : Set F).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ G' g := by exact_mod_cast hT.trans hN

end Corollaries_1.NumberFieldPolynomials_4
