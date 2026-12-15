import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem dedekind_field_property_5 : field_basis_condition := by
  intro standard dedekind_domain_condition_17 parts exists_finsupp_finite_place_exponents local_section_differential k K _ _ _ _ h_ne_79 h_mem_1663 Q hQ h_ne_160
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact h_ne_160 (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have h_loc_8926 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have h_loc_5323 : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((exists_finsupp_finite_place_exponents k K h_ne_79).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K h_ne_79 u⁻¹ h_loc_5323
  set t : K := u⁻¹ with ht
  set A := exists_seq_lift_with_algebraic_extension k t with hA
  set B := exists_seq_lift_with_algebraic_extension k t⁻¹ with hB
  have h_loc_19459 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr h_loc_8926
  have h_loc_19655 := hcov.1
  have h_loc_9556 : IsDedekindDomain A.toSubring := h_loc_19655.is_dedekind_domain
  have h_loc_6525 : IsFractionRing A.toSubring K := h_loc_19655.fraction
  have filtered_interpolant : FiniteDimensional k (H A B) := (local_section_differential k K h_ne_79 h_mem_1663 t h_loc_5323).1
  have h_loc_9527 : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring h_loc_9556 h_loc_6525 {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact h_loc_19459)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW h_le_4083 => ?_⟩
    exact hf2 W (by simpa using hW) h_le_4083
  choose f h_mem_1557 h_mem_1994 using h_loc_9527
  have h_loc_4663 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (dedekind_domain_condition_17 K A.toSubring h_loc_9556 h_loc_6525).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases h_le_3994 : W = Q
    · subst h_le_3994
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem h_loc_8926 _) (h_mem_1557 j)) W.one_mem
    · have h_le_4259 : t ∈ W := (hsub W (h_loc_4663 W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem h_le_4259 _) (h_mem_1994 j W h_le_3994 hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have h_linIndep_45 : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, mul_vec_mem_kernel⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_45
  set s : K := ∑ i, g i • f i with hs
  have hsN : s ∈ A.toSubmodule ⊔ B.toSubmodule := by
    have hq : Submodule.Quotient.mk (p := (A.toSubmodule ⊔ B.toSubmodule).submoduleOf
        (A ⊔ B).toSubmodule) (∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule)) = 0 := by
      rw [← Submodule.mkQ_apply, map_sum, ← hg0]
      simp only [map_smul, Submodule.mkQ_apply, v]
    have := (Submodule.Quotient.mk_eq_zero _).mp hq
    change ((∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule) : (A ⊔ B).toSubmodule) : K) ∈
      A.toSubmodule ⊔ B.toSubmodule at this
    simpa [hs, Submodule.coe_sum] using this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsN
  have h_le_6884 : a ∈ A := ha
  have h_le_1937 : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro h_loc_24222
    have h_le_313 : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (h_loc_19459 h_le_6884) h_loc_24222
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (h_mem_1557 i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem h_le_313 hdiff
      simpa using this
    have eva_108 : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [mul_vec_mem_kernel]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' eva_108 with hm
    have h_loc_5390 : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem eva_108
      simpa [hm] using this
    have hvu : 1 < Q.valuation u := by
      rw [← not_le, Q.valuation_le_one_iff]; exact hu
    have hvc : ∀ c : k, c ≠ 0 → Q.valuation (algebraMap k K c) = 1 := by
      intro c hc
      have hx : algebraMap k K c ≠ 0 := by simpa using hc
      apply le_antisymm ((Q.valuation_le_one_iff _).mpr (hQ c))
      have h2 := (Q.valuation_le_one_iff _).mpr (hQ c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mp h2
    have h_loc_5629 : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have height_cons_one_le_sum : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have has_fderiv_at_im_of_has_deriv_at : i ≠ m := by simpa using hi
        rw [h_loc_5629 m h_loc_5390]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ height_cons_one_le_sum)
        · rw [h_loc_5629 i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => has_fderiv_at_im_of_has_deriv_at (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [h_loc_5629 m h_loc_5390] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' h_loc_24236
    rcases hcov.2.2 Q' h_loc_24236 with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (h_loc_24236 _) (h_mem_1994 i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' h_le_6884)
    · exact hB' h_le_1937

end w_arith.SmoothCurve_1
