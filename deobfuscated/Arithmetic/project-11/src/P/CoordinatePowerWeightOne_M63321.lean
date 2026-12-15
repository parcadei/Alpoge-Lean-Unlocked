import P.ShiftedEntryEqDiagonalEntry_M23768

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

theorem constant_coeff_map_witt {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def coordinate_relation_term_2 {κ : Type} (m : ℕ) (l : κ) : RelationTerm fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coordinate_power_weight_one (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) (Finsupp.single (coordinate_relation_term_2 m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, coordinate_relation_term_2, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem witt_eval_map_frobenius (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    disjoint_average_norm_dist_bounds p (fun _ : ι × κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (map ((iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => exists_universal_support_polynomial p (fun _ : ι × κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  haveI : CharP (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (fun _ : ι × κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom.comp
      ((map ((iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => exists_universal_support_polynomial p (fun _ : ι × κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, constant_coeff_map_witt, iterateFrobenius_def, disjoint_average_norm_dist_bounds, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem multivariate_degree_condition_holds : witt_shifted_entry_membership_condition := by
  intro N q d t u p _ R _ σ B h_loc_13883 M M₀ sec_103 j₁ j₂ x i hk
  let v := coordinate_relation_term_2 (packing_count N q t) (x, i)
  have hsupp : (X v ^ p ^ packing_count N q t :
      Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_block_index_type N q d × Fin d => packing_count N q t + 1).support =
      {Finsupp.single v (p ^ packing_count N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := coordinate_power_weight_one p (packing_count N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ packing_count N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · rw [witt_eval_map_frobenius]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
