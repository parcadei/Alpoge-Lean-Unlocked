import P.MappedPolynomialMemWittRelationSpan_M63488

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

theorem prime_char_polynomial_average (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (IntegralLieBracketBasis r) ℤ) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (Int.castRingHom K) f) =
      ((aeval (exists_universal_support_polynomial p (block_index r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (Pol_101 K (block_index r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (Pol_101 K (block_index r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (block_index r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Pol_101 K (block_index r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (exists_universal_support_polynomial p (block_index r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((disjoint_average_norm_dist_bounds p (block_index r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (Pol_101 K (block_index r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (exists_universal_support_polynomial p (block_index r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, disjoint_average_norm_dist_bounds, block_index, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def siegel_geometry_of_analytic_data (m : ℕ) (j : Fin 7) : RelationTerm (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem prime_power_label_value (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Fin 7 → ℝ) (Finsupp.single (siegel_geometry_of_analytic_data m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, siegel_geometry_of_analytic_data, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem polynomial_coordinate_theorem : mapped_polynomial_mem_witt_relation_span := by
  intro p _ r m k j hk
  haveI : CharP (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  let v := siegel_geometry_of_analytic_data m j
  have hsupp : (X v ^ p ^ m : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := prime_power_label_value p m j
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · rw [prime_char_polynomial_average]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

end w_arith.A
