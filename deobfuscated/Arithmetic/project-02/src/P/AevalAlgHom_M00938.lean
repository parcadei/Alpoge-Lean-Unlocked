module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.PowPreservesCoordinatePair_M72775

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Polynomial w_arith.V.EffectiveForm_1

namespace is_finite_place

theorem mod_monic_mul_pow_eq_sum {j : ℕ} (hj : j ≠ 0) (p : ℤ[X]) (k : ℕ) :
    (p * X ^ k) %ₘ (X ^ j - 1) = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j) := by
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  rw [modByMonic_eq_of_dvd_sub hg (p₂ := ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j)),
    (modByMonic_eq_self_iff hg).2]
  · rw [show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], degree_X_pow_sub_C (Nat.pos_of_ne_zero hj),
      degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Nat.mod_lt (l + k) (Nat.pos_of_ne_zero hj)
    omega
  · rw [show p * X ^ k = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ l * X ^ k by
      rw [← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow], ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show (X : ℤ[X]) ^ (l + k) = X ^ ((l + k) % j) * (X ^ j) ^ ((l + k) / j) by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div], ← mul_sub_one]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow (X ^ j : ℤ[X]) 1 ((l + k) / j)

theorem abs_coeff_cyclic_remainder_le {j c : ℕ} (hj : j ≠ 0) {p : ℤ[X]} (hp : TaylorValuationEstimates c p) (k i : ℕ) :
    |((p * X ^ k) %ₘ (X ^ j - 1)).coeff i| ≤ (((c + 1) * c : ℕ) : ℤ) := by
  rw [mod_monic_mul_pow_eq_sum hj, finsetSum_coeff]
  have h_loc_5629 : ∀ l ∈ Finset.range (p.natDegree + 1), |(C (p.coeff l) * X ^ ((l + k) % j)).coeff i| ≤ (c : ℤ) := by
    intro l _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hp.2 l
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_loc_5629).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right c (Nat.succ_le_succ hp.1)

theorem exists_bounded_bezout_constant {Φ : ℤ[X]} (hΦ : integer_polynomial_valuation_condition Φ) {c j : ℕ} (hc : TaylorValuationEstimates c Φ) (hj : j ≠ 0) :
    ∃ (a b : ℤ[X]) (R : ℤ), R ≠ 0 ∧ R.natAbs ≤ j.factorial * ((c + 1) * c) ^ j ∧
      a * Φ + b * (X ^ j - 1) = C R := by
  classical
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  let pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = j := by
    rw [AdjoinRoot.powerBasis'_dim, show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], natDegree_X_pow_sub_C]
  let L := Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ)
  have hch : aeval (AdjoinRoot.mk (X ^ j - 1) Φ) L.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly L
  have uniform_intermediate_valuation_condition_1 : ∀ r : ℤ[X], aeval (AdjoinRoot.mk (X ^ j - 1) Φ) r = AdjoinRoot.mk (X ^ j - 1) (aeval Φ r) := by
    intro r
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
  obtain ⟨b, hb⟩ : (X ^ j - 1 : ℤ[X]) ∣ Φ * aeval Φ L.charpoly.divX + C (L.charpoly.coeff 0) := by
    have h := hch
    rw [← X_mul_divX_add L.charpoly, map_add, map_mul, aeval_X, aeval_C, uniform_intermediate_valuation_condition_1, AdjoinRoot.algebraMap_eq] at h
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_C]
    exact h
  have dif_105 : L.det ≠ 0 := by
    obtain ⟨a₀, b₀, R₀, hR₀, h₀⟩ := hΦ j hj
    have e := congrArg (AdjoinRoot.mk (X ^ j - 1)) h₀
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] at e
    have en := congrArg (Algebra.norm ℤ) e
    have hn : Algebra.norm ℤ (AdjoinRoot.mk (X ^ j - 1) Φ) = L.det := Algebra.norm_eq_matrix_det pb.basis _
    rw [map_mul, Algebra.norm_algebraMap_of_basis pb.basis, hn] at en
    intro h0
    rw [h0, mul_zero] at en
    exact pow_ne_zero _ hR₀ en.symm
  have h_loc_25190 := Matrix.det_eq_sign_charpoly_coeff L
  refine ⟨-aeval Φ L.charpoly.divX, b, L.charpoly.coeff 0, fun h0 => dif_105 (by rw [h_loc_25190, h0, mul_zero]), ?_,
    by linear_combination -hb⟩
  have h_loc_576 : ∀ i k, AbsoluteValue.abs (L i k) ≤ (((c + 1) * c : ℕ) : ℤ) := by
    intro i k
    change |Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ) i k| ≤ _
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    dsimp only
    rw [← map_pow, ← map_mul]
    change |((AdjoinRoot.powerBasisAux' hg).repr _ i)| ≤ _
    have hr := AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg (AdjoinRoot.mk (X ^ j - 1) (Φ * X ^ (k : ℕ))) i
    rw [AdjoinRoot.modByMonicHom_mk] at hr
    erw [hr]
    exact abs_coeff_cyclic_remainder_le hj hc _ _
  have hle := Matrix.det_le h_loc_576
  have hcard : Fintype.card (Fin pb.dim) = j := by rw [Fintype.card_fin, hdim]
  rw [h_loc_25190, hcard, AbsoluteValue.abs_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast at hle ⊢
  rwa [nsmul_eq_mul] at hle

section Conjugate
variable {W : Type} [AddCommGroup W] {e e' f : Module.End ℤ W}

theorem conjugate_pow (h₁ : e' * e = 1) (h₂ : e * e' = 1) (n : ℕ) : (e' * f * e) ^ n = e' * f ^ n * e := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc e e', h₂, one_mul]

theorem aeval_alg_hom (h₁ : e' * e = 1) (h₂ : e * e' = 1) (p : ℤ[X]) :
    aeval (e' * f * e) p = e' * aeval f p * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, conjugate_pow h₁ h₂]
    simp only [← mul_assoc]
    rw [Algebra.commutes a e']

end Conjugate

theorem taylor_estimates_mul_sub_one {c : ℕ} {Φ : ℤ[X]} (hΦ : TaylorValuationEstimates c Φ) : TaylorValuationEstimates (2 * c + 1) (Φ * (X - C 1)) := by
  refine ⟨natDegree_mul_le.trans (by have := natDegree_X_sub_C_le (1 : ℤ); have := hΦ.1; omega), fun i => ?_⟩
  rw [mul_sub, mul_comm Φ, coeff_sub, mul_comm, C_1, mul_one]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_sub, Int.natAbs_neg]; have := hΦ.2 0; omega
  · rw [coeff_mul_X]
    have := Int.natAbs_sub_le (Φ.coeff i) (Φ.coeff (i + 1))
    have := hΦ.2 i; have := hΦ.2 (i + 1); omega

end is_finite_place

open is_finite_place in
theorem finite_place_criterion_4 : is_finite_place := by
  intro G G' blo_104 projective_scalar_extension h_loc_2549 S g θ hab Ω _ _ _ _ _ _ P o ξ T Ψ F h_diff_80 hFg
  classical
  have hG : Num_100 G := blo_104.1
  obtain ⟨V, σ, Φ, hV, h_arg_5454, h_loc_48, h_le_1695, hΦ, hΦs, hrel⟩ := projective_scalar_extension S g θ hab Ω P o ξ T Ψ F h_diff_80 hFg
  have h_loc_9611 : ∀ {i x : ℕ}, i ≤ 99 → x ≤ G^[i] g → x ≤ G' g := fun hi hx =>
    hx.trans ((hG.iterate_le_size_add_mul hi le_rfl).trans ((hG.iterate_le_jump_2 (n := 99)
      (by have := hG.add_le_iterate_succ_of_le_iterate_2 99 g; omega)).trans (by simpa using blo_104.2 g)))
  set c := G g
  have hc1 : c ≤ G^[1] g := le_rfl
  have nor_101 : c ≤ G^[2] g := hG.up hc1 (by norm_num)
  have hg1 : g ≤ 2 * c + 1 := by have := hG.weight_lt_of_boundary_bound g; omega
  have hc3 : 2 * c + 1 ≤ G^[3] g := by
    have h3 : 3 * c ≤ G^[3] g := hG.mat_101 (x := 3) (le_trans (by norm_num) (hG.thousand_le_majorant g)) nor_101
    have := hG.weight_lt_of_boundary_bound g
    omega
  set j := (G (2 * c + 1)).factorial
  have h_le_3449 : j ≤ G^[5] g := hG.factorial_mul_exp_pow_le (hG.apply_le_iterate_succ hc3)
  have h1 : 1 ≤ G^[1] g := by have := hG.weight_lt_of_boundary_bound g; change 1 ≤ G g; omega
  have hB : (c + 1) * c ≤ G^[5] g := hG.up (hG.mat_101 (hG.lev_100 hc1 h1) nor_101) (by norm_num)
  · have hR := hG.mat_101 (hG.factorial_mul_exp_pow_le h_le_3449) (hG.up (hG.pow_le_span_bounded_monomials hB h_le_3449) (by norm_num))
    have h_loc_3015 : Φ ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
      have h1 := congrArg (Polynomial.eval 1) h
      have h2 : (0 : ℤ) = R := by simpa using h1
      exact hR h2.symm
    obtain ⟨a, b, R, hlo_118, h_loc_14013, hab'⟩ := exists_bounded_bezout_constant hΦ hΦs (Nat.factorial_ne_zero (G (2 * c + 1)))
    refine ⟨V, R.natAbs, hV.mono (h_loc_9611 (i := 1) (by norm_num) hc1), h_arg_5454, Int.natAbs_ne_zero.2 hlo_118,
      h_loc_9611 (i := 7) (by norm_num) (h_loc_14013.trans hR), ?_⟩
    intro x w n hx hgen hn hfix τ h_mem_715 h_arg_9225
    have hstab : ∀ ρ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, ρ t = t) → ∀ h ∈ Ψ.H, S.arithmeticAction_1 ρ h ∈ Ψ.H :=
      fun ρ hρ h hh => ((Ψ.polynomial_condition_of_descent ρ fun t ht => hρ t (h_arg_5454 ht)) h).2.1 hh
    have h_loc_22248 : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        Polynomial.aeval (S.arithmeticAction_1 σ) Φ (S.arithmeticAction_1 ρ x - x) ∈ Ψ.H := fun ρ h_ne_zero_583 h_mem_2258 =>
      hrel x w n hx (hgen.mono (h_loc_9611 (i := 1) (by norm_num) hc1)) hn hfix ρ h_ne_zero_583 h_mem_2258
    have hper : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        (S.arithmeticAction_1 σ ^ j) (S.arithmeticAction_1 ρ x) - S.arithmeticAction_1 ρ x ∈ Ψ.H := by
      intro ρ h_ne_zero_583 h_mem_2258
      have h_mem_1260 : ∀ t ∈ V, ρ⁻¹ t = t := fun t ht => by
        rw [AlgEquiv.aut_inv]; exact ρ.symm_apply_eq.2 (h_mem_2258 t ht).symm
      have e₁ : S.arithmeticAction_1 ρ⁻¹ * S.arithmeticAction_1 ρ = 1 := by rw [← S.matrix_mul_action_eq_comp_apply, inv_mul_cancel, S.one_matrix_action]
      have e₂ : S.arithmeticAction_1 ρ * S.arithmeticAction_1 ρ⁻¹ = 1 := by rw [← S.matrix_mul_action_eq_comp_apply, mul_inv_cancel, S.one_matrix_action]
      have hE : ∀ z, S.arithmeticAction_1 ρ (S.arithmeticAction_1 ρ⁻¹ z) = z := fun z => by
        rw [← Module.End.mul_apply, e₂, Module.End.one_apply]
      have hconj : S.arithmeticAction_1 (ρ⁻¹ * σ * ρ) = S.arithmeticAction_1 ρ⁻¹ * S.arithmeticAction_1 σ * S.arithmeticAction_1 ρ := by rw [S.matrix_mul_action_eq_comp_apply, S.matrix_mul_action_eq_comp_apply]
      have hx₁ : Polynomial.aeval (S.arithmeticAction_1 (ρ⁻¹ * σ * ρ)) (Φ * (X - C 1)) x ∈ Ψ.H := by
        rw [hconj, aeval_alg_hom e₁ e₂, Module.End.mul_apply, Module.End.mul_apply, map_mul, Module.End.mul_apply]
        refine hstab _ h_mem_1260 _ ?_
        have hd : Polynomial.aeval (S.arithmeticAction_1 σ) (X - C 1 : ℤ[X]) (S.arithmeticAction_1 ρ x) = (S.arithmeticAction_1 (σ * ρ) x - x) - (S.arithmeticAction_1 ρ x - x) := by
          rw [S.matrix_mul_action_eq_comp_apply]; simp
        rw [hd, map_sub]
        exact Ψ.H.sub_mem (h_loc_22248 _ (F.fixingSubgroup.mul_mem h_loc_48 h_ne_zero_583) fun t ht => by
          rw [AlgEquiv.mul_apply, h_mem_2258 t ht, h_le_1695 t ht]) (h_loc_22248 ρ h_ne_zero_583 h_mem_2258)
      have hd := h_loc_2549 S (2 * c + 1) θ (hab.1.mono hg1) Ω P o ξ T (Ψ.mono hg1) (ρ⁻¹ * σ * ρ) (Φ * (X - C 1)) x w
        (fun t ht => by
          have ht' := h_arg_5454 ht
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h_mem_2258 t ht', h_le_1695 t ht', h_mem_1260 t ht'])
        (mul_ne_zero h_loc_3015 (X_sub_C_ne_zero 1)) (taylor_estimates_mul_sub_one hΦs) hx
        (hgen.mono (h_loc_9611 (i := 4) (by norm_num) (hG.apply_le_iterate_succ hc3))) hx₁
      change (S.arithmeticAction_1 (ρ⁻¹ * σ * ρ) ^ j) x - x ∈ Ψ.H at hd
      rw [hconj, conjugate_pow e₁ e₂] at hd
      have := hstab ρ h_mem_2258 _ hd
      rwa [map_sub, Module.End.mul_apply, Module.End.mul_apply, hE] at this
    have h₁ := hper τ h_mem_715 h_arg_9225
    have h₀ := hper 1 (one_mem _) fun t _ => rfl
    rw [S.one_matrix_action, Module.End.one_apply] at h₀
    have h₂ : (S.arithmeticAction_1 σ ^ j) (S.arithmeticAction_1 τ x - x) - (S.arithmeticAction_1 τ x - x) ∈ Ψ.H := by
      rw [map_sub]
      convert Ψ.H.sub_mem h₁ h₀ using 1
      abel
    have h_le_1430 := normalized_valuation_condition.smul_mem_of_polynomial_relation Ψ.H (hstab σ h_le_1695) hab' (h_loc_22248 τ h_mem_715 h_arg_9225) h₂
    have log_height_nat_cast_le_finrank_mul : ((R.natAbs : ℤ)) • (S.arithmeticAction_1 τ x - x) ∈ Ψ.H := by
      rcases Int.natAbs_eq R with h | h
      · rwa [← h]
      · rw [show (R.natAbs : ℤ) = -R by omega, neg_zsmul]
        exact Ψ.H.neg_mem h_le_1430
    rwa [natCast_zsmul] at log_height_nat_cast_le_finrank_mul

end Corollaries_1.LogCotangent_1
