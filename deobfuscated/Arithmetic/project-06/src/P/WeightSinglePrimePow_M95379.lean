import P.MvPolynomialCoordinateCondition_M29530

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (semilinear_degree_transfer)

namespace mapped_polynomial_mem_witt_relation_span

theorem witt_evaluation_transfer_coeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) f) =
      (eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (Pol_101 K (block_index r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (Pol_101 K (block_index r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (block_index r m) K).toRingHom.comp (map (semilinear_degree_transfer p K m)) =
      (iterateFrobenius (Pol_101 K (block_index r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [semilinear_degree_transfer, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [disjoint_average_norm_dist_bounds, iterateFrobenius_def, WittVector.constantCoeff_apply, block_index]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem weight_single_prime_pow (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : RelationTerm (fun _ : ι => m + 1))
    (wed_100 : v.1.2 = 0) : finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, nsmul_eq_mul, Nat.cast_pow, wed_100, zero_add]
  field_simp
  ring

end mapped_polynomial_mem_witt_relation_span

open mapped_polynomial_mem_witt_relation_span in
theorem polynomial_coordinate_theorem : mapped_polynomial_mem_witt_relation_span := by
  intro p _ K _ _ r m k ρ j hk
  let v : RelationTerm (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := weight_single_prime_pow p m v rfl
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
  · rw [witt_evaluation_transfer_coeff]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
