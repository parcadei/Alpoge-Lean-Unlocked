module
public import P.RowDependenceOrExistsInvertibleMinor_M04981

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests.IntegralMvPolynomial

open MvPolynomial

variable {n : ℕ}

theorem leading_coeff_fin_succ_equiv (Δ : MvPolynomial (Fin (n + 2)) ℚ)
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) :
    (finSuccEquiv ℚ (n + 1) Δ).leadingCoeff = C (Δ.coeff (Finsupp.single 0 Δ.totalDegree)) := by
  have exists_weighted_homogeneous_monic_relation : Δ.degreeOf 0 = Δ.totalDegree := by
    refine le_antisymm (degreeOf_le_totalDegree Δ 0) ?_
    have := monomial_le_degreeOf 0 (mem_support_iff.2 hΔ)
    simpa using this
  rw [Polynomial.leadingCoeff, natDegree_finSuccEquiv, exists_weighted_homogeneous_monic_relation]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [finSuccEquiv_coeff_coeff, coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp [Finsupp.cons_zero_eq_single_zero]
  · rw [ite_eq_right_iff.2 fun h => absurd h.symm hm]
    apply coeff_eq_zero_of_totalDegree_lt
    have key : ∑ i ∈ (m.cons Δ.totalDegree).support, (m.cons Δ.totalDegree) i =
        Δ.totalDegree + ∑ i ∈ m.support, m i := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.1 hi),
        Fin.sum_univ_succ, Finsupp.cons_zero,
        Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.1 hi)]
      simp [Finsupp.cons_succ]
    have hpos : 0 < ∑ i ∈ m.support, m i := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
        (Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi)
    rw [key]
    omega

theorem fin_succ_monic_nat_degree (Δ : MvPolynomial (Fin (n + 2)) ℚ)
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) :
    (Polynomial.C (C (Δ.coeff (Finsupp.single 0 Δ.totalDegree))⁻¹) * finSuccEquiv ℚ (n + 1) Δ).Monic := by
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leading_coeff_fin_succ_equiv Δ hΔ, ← map_mul, inv_mul_cancel₀ hΔ, map_one]

theorem exists_prime_divisor_mem_prime_ideal {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {𝔭 : Ideal R}
    (h_prime_4 : 𝔭.IsPrime) {a : R} (ha : a ≠ 0) (h_arg_5753 : a ∈ 𝔭) : ∃ f, Prime f ∧ f ∣ a ∧ f ∈ 𝔭 := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl ha
  | h₂ x hx => exact absurd (Ideal.eq_top_of_isUnit_mem _ h_arg_5753 hx) h_prime_4.ne_top
  | h₃ a p ha0 hp ih =>
    rcases h_prime_4.mem_or_mem h_arg_5753 with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨f, hf, period_pairing_add_left_1, h_loc_23861⟩ := ih ha0 h
      exact ⟨f, hf, period_pairing_add_left_1.mul_left _, h_loc_23861⟩

theorem integral_quotient_of_pure_top_term (Δ : MvPolynomial (Fin (n + 2)) ℚ)
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) {𝔭 : Ideal (MvPolynomial (Fin (n + 2)) ℚ)}
    (h_prime_4 : 𝔭.IsPrime) (h_mem_13 : Δ ∈ 𝔭) (hbot : 𝔭.comap (rename Fin.succ : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _) = ⊥) :
    ∃ f, Prime f ∧ 𝔭 = Ideal.span {f} := by
  classical
  have h_ne_zero_829 : Δ ≠ 0 := fun h => by simp [h] at hΔ
  obtain ⟨f, hf, h_loc_19515, h_loc_23861⟩ := exists_prime_divisor_mem_prime_ideal h_prime_4 h_ne_zero_829 h_mem_13
  refine ⟨f, hf, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 h_loc_23861)⟩
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  let _ : Algebra (MvPolynomial (Fin (n + 1)) ℚ) (MvPolynomial (Fin (n + 2)) ℚ ⧸ Ideal.span {f}) :=
    ((Ideal.Quotient.mk _).comp (rename Fin.succ).toRingHom).toAlgebra
  have heval : ∀ F, Ideal.Quotient.mk (Ideal.span {f}) F = (finSuccEquiv ℚ (n + 1) F).eval₂
      (algebraMap (MvPolynomial (Fin (n + 1)) ℚ) _) (Ideal.Quotient.mk _ (X 0)) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval₂_C]
      show _ = Ideal.Quotient.mk _ (rename Fin.succ (C a))
      rw [rename_C]
    | add p q hp hq => rw [map_add, hp, hq, map_add, Polynomial.eval₂_add]
    | mul_X p i hp =>
      rw [map_mul, hp, map_mul, Polynomial.eval₂_mul]
      congr 1
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]
      · rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]
        show _ = Ideal.Quotient.mk _ (rename Fin.succ (X j))
        rw [rename_X]
  have hx0 : IsIntegral (MvPolynomial (Fin (n + 1)) ℚ) (Ideal.Quotient.mk (Ideal.span {f}) (X 0)) := by
    refine ⟨_, fin_succ_monic_nat_degree Δ hΔ, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← heval,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h_loc_19515), mul_zero]
  have : Algebra.IsIntegral (MvPolynomial (Fin (n + 1)) ℚ) (MvPolynomial (Fin (n + 2)) ℚ ⧸ Ideal.span {f}) :=
    ⟨fun x => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [heval, ← Polynomial.aeval_def]
      exact adjoin_le_integralClosure hx0 (Polynomial.aeval_mem_adjoin_singleton _ _)⟩
  have hI : (𝔭.map (Ideal.Quotient.mk (Ideal.span {f}))).under (MvPolynomial (Fin (n + 1)) ℚ) = ⊥ := by
    rw [eq_bot_iff] at hbot ⊢
    intro g hg
    apply hbot
    rw [Ideal.mem_comap]
    have hg' : Ideal.Quotient.mk _ (rename Fin.succ g) ∈ 𝔭.map (Ideal.Quotient.mk (Ideal.span {f})) := hg
    exact (Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem _).2 h_loc_23861)).1 hg'
  have h_loc_13218 := Ideal.eq_bot_of_under_eq_bot hI
  intro x hx
  have hx' : Ideal.Quotient.mk (Ideal.span {f}) x ∈ 𝔭.map (Ideal.Quotient.mk (Ideal.span {f})) :=
    Ideal.mem_map_of_mem _ hx
  rw [h_loc_13218, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx'
  exact hx'

theorem aeval_vars_eq_map {N : ℕ} (p : MvPolynomial (Fin N) ℤ) :
    aeval (X : Fin N → MvPolynomial (Fin N) ℚ) p = map (Int.castRingHom ℚ) p := by
  have : (aeval (X : Fin N → MvPolynomial (Fin N) ℚ) : MvPolynomial (Fin N) ℤ →ₐ[ℤ] _).toRingHom =
      map (Int.castRingHom ℚ) :=
    MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by simp)
  exact DFunLike.congr_fun this p

public theorem integral_polynomial_elimination : integral_polynomial_condition_37 := by
  intro stable_subspace_of_commuting_span K _ _ N n z b rel Δ hind hint hclosed exists_det_difference_representation hΔ
  classical
  set 𝔞 := Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
    {map (Int.castRingHom ℚ) (rename b Δ)} ∪
    {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (row_100 rel B e)})
    with depth_mul_dist_le
  set h_loc_19061 := map (Int.castRingHom ℚ) Δ with h_arg_3370
  have h_ne_zero_531 : h_loc_19061.coeff (Finsupp.single 0 h_loc_19061.totalDegree) ≠ 0 := by
    have exists_weighted_homogeneous_monic_relation : h_loc_19061.totalDegree = Δ.totalDegree := by
      simp only [h_arg_3370, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective Δ (f := Int.castRingHom ℚ) Int.cast_injective]
    rw [exists_weighted_homogeneous_monic_relation, h_arg_3370, coeff_map, eq_intCast]
    exact_mod_cast hΔ
  have hlo_102 : ∀ q : Ideal (MvPolynomial (Fin N) ℚ), q.IsPrime → 𝔞 ≤ q →
      q.comap (rename (b ∘ Fin.succ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _) ≠ ⊥ := by
    intro q hq h_arg_8322 hbot
    have h_prime_4 : (q.comap (rename b : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] _)).IsPrime := Ideal.comap_isPrime _ _
    have h_mem_13 : h_loc_19061 ∈ q.comap (rename b : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] _) := by
      rw [Ideal.mem_comap, h_arg_3370, ← map_rename]
      exact h_arg_8322 (Ideal.subset_span (Or.inl (Or.inr rfl)))
    have h_loc_5791 : (q.comap (rename b : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] _)).comap
        (rename Fin.succ : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _) = ⊥ := by
      rw [eq_bot_iff] at hbot ⊢
      intro x hx
      apply hbot
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename] at hx
      rw [Ideal.mem_comap]
      exact hx
    obtain ⟨f, hf, h_arg_10032⟩ := integral_quotient_of_pure_top_term h_loc_19061 h_ne_zero_531 h_prime_4 h_mem_13 h_loc_5791
    have h_loc_12150 : RingHom.ker (aeval (R := ℚ) z) ≤ q := by
      rw [exists_det_difference_representation]
      exact le_trans (Ideal.span_mono fun x hx => Or.inl (Or.inl hx)) h_arg_8322
    obtain ⟨B, e, hB, dif_105⟩ := stable_subspace_of_commuting_span K (Fin N) ℕ (Fin (n + 2)) z b rel q f hind hint hclosed exists_det_difference_representation hq h_loc_12150 hf h_arg_10032
    simp only [Fintype.card_fin] at hB
    apply dif_105
    convert h_arg_8322 (Ideal.subset_span (Or.inr ⟨B, e, hB, rfl⟩)) using 1
    rw [row_100, ← aeval_vars_eq_map, AlgHom.map_det]
    rfl
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin N) ℚ) 𝔞
  have hex : ∀ q ∈ 𝔞.minimalPrimes, ∃ x ∈ q.comap (rename (b ∘ Fin.succ) : MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] _),
      x ≠ 0 := fun q hq => Submodule.exists_mem_ne_zero_of_ne_bot (hlo_102 q hq.1.1 hq.1.2)
  choose! g hg hg0 using hex
  have hne_106 : ∏ q ∈ hfin.toFinset, g q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => hg0 q (hfin.mem_toFinset.1 hq)
  have h_loc_1568 : rename (b ∘ Fin.succ) (∏ q ∈ hfin.toFinset, g q) ∈ 𝔞.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.2 fun q hq => ?_
    have h1 : rename (b ∘ Fin.succ) (g q) ∈ q := hg q hq
    exact Ideal.mem_of_dvd q (map_dvd _ (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 hq))) h1
  obtain ⟨k, hk⟩ := h_loc_1568
  exact ⟨(∏ q ∈ hfin.toFinset, g q) ^ k, pow_ne_zero _ hne_106, by rw [map_pow]; exact hk⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests.IntegralMvPolynomial
