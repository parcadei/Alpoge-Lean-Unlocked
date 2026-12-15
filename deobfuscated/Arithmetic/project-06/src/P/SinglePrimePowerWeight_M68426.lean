import P.ExistsNonzeroIntegerSpecialization_M38878

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem witt_eval_constant_coeff_pow {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (exists_universal_support_polynomial p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (Pol_101 K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (Pol_101 K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (Pol_101 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (exists_universal_support_polynomial p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((disjoint_average_norm_dist_bounds p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (Pol_101 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (exists_universal_support_polynomial p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, disjoint_average_norm_dist_bounds]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem single_prime_power_weight {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : RelationTerm (fun _ : σ => m + 1))
    (wed_100 : v.1.2 = 0) : finrank_adjoin_le_card_of_galois_labels p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, wed_100, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem polynomial_degree_condition_holds_10 : augmented_witt_lift_coeff_membership := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  have h_loc_16210 := witt_eval_constant_coeff_pow p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (augmented_polynomial_family (s := s) n k τ ρ u i)
  refine ⟨h_loc_16210, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_loc_3057 : 1 ≤ trace_projected_ad_mul_ad k := by
    have h_loc_9582 := Nat.one_le_pow 8 k hk
    unfold trace_projected_ad_mul_ad
    omega
  let v : RelationTerm (fun _ : base_or_paired_fiber_index κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : base_or_paired_fiber_index κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation := single_prime_power_weight (σ := base_or_paired_fiber_index κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast h_loc_3057
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable, Nat.add_sub_cancel]
    rfl

end w_arith.E.finsupp_integer_weight_compatibility
