module
public import P.MultidegreeRename_M55100
public import P.ExistsLipschitzRemainder_M00584
public import P.NumberFieldPolynomialRelation_M67750

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion

theorem derivation_scalar_integrality.mono {S : System} {d : ℕ} {ε : ℝ} {e e' : ℕ} {C C' : ℝ} (h : derivation_scalar_integrality S d ε e C) (he : e ≤ e')
    (hC : C ≤ C') : derivation_scalar_integrality S d ε e' C' := by
  intro F _ _ hd x v hx
  rcases h F hd x v hx with ⟨H, eva_108, hs, hz⟩ | hle
  · exact Or.inl ⟨H, eva_108, projective_point_field_condition_mono_1 he hs, hz⟩
  · exact Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl hC)))

theorem derivation_scalar_integrality.rename_sum_coordinates_compatible {S T : System} (h_loc_2624 : S.σ ≃ T.σ) (h_loc_12029 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B)
    (hβ : ∀ l, T.β (Equiv.sumCongr h_loc_2624 h_loc_12029 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (h_loc_12029 i) = rename (Equiv.sumCongr h_loc_2624 h_loc_12029) (S.ρ i)) {ε : ℝ} (hε : 0 ≤ ε) {d e : ℕ}
    {C : ℝ} (hT : derivation_scalar_integrality T d ε e C) : derivation_scalar_integrality S d ε e C := by
  set E := Equiv.sumCongr h_loc_2624 h_loc_12029 with hE
  have h_loc_1938 : ∀ s, E (.inl s) = .inl (h_loc_2624 s) := fun _ => rfl
  have h_loc_10992 : ∀ t, E.symm (.inl t) = .inl (h_loc_2624.symm t) := fun _ => rfl
  have h_loc_25063 : ∀ j, E.symm (.inr j) = .inr (h_loc_12029.symm j) := fun _ => rfl
  have h_loc_17569 : ∀ i, T.ρ i = rename E (S.ρ (h_loc_12029.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have h_loc_19859 : ∀ s, T.β (.inl (h_loc_2624 s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← h_loc_1938, hβ]
  have h_iff_20 : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (h_loc_2624.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← h_loc_19859, Equiv.apply_symm_apply]
  intro F _ _ hd x v hx
  obtain ⟨h0, dif_105, h_loc_16134, htan⟩ := hx
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (h_loc_2624.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (h_loc_12029.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [h_loc_17569 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have h_loc_6446 : T.CubicSplittingHeightData x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [h_loc_17569 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix h_loc_12029.symm h_loc_12029.symm := by
        ext i j
        simp [hpd, h_loc_25063]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact dif_105
    · rw [hv', h_loc_10992, h_loc_16134]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (h_loc_2624.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (h_loc_12029.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (h_loc_2624.symm s) l * aeval x (pderiv l (S.ρ (h_loc_12029.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (h_loc_2624.symm s) l * aeval x (pderiv l (S.ρ (h_loc_12029.symm i))))
        _ = 0 := htan _ _
  rcases hT F hd x' v' h_loc_6446 with ⟨H, eva_108, hs, hz⟩ | hle
  · left
    have hL : ∀ t, extend_exponents_by_zero S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (h_loc_2624.symm t))) 1 := by
      intro t
      funext b
      rw [extend_exponent_by_zero_apply, h_iff_20]
      by_cases hb : b ∈ Set.range S.β
      · rw [dif_pos hb, Pi.single_apply, Pi.single_apply]
        simp only [eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · rw [dif_neg hb, Pi.single_apply, if_neg]
        rintro rfl
        exact hb ⟨_, rfl⟩
    refine ⟨rename h_loc_2624.symm H, fun h => eva_108 (rename_injective _ h_loc_2624.symm.injective (by rw [h, map_zero])),
      mul_108 h_loc_2624.symm (extend_exponents_by_zero S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ h_loc_2624.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', h_loc_10992]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl},
        T.β ∘ (E ∘ I.1 ∘ h_loc_2624.symm) = T.β ∘ Sum.inl := by
      intro I
      funext t
      have h1 := congrFun I.2 (h_loc_2624.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, h_iff_20]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl},
        S.β ∘ (E.symm ∘ I.1 ∘ h_loc_2624) = S.β ∘ Sum.inl := by
      intro I
      funext s
      have h1 := congrFun I.2 (h_loc_2624 s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I.1 (h_loc_2624 s)), h_loc_19859] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} ≃
        {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl} :=
      { toFun := fun I => ⟨E ∘ I.1 ∘ h_loc_2624.symm, hJ1 I⟩
        invFun := fun I => ⟨E.symm ∘ I.1 ∘ h_loc_2624, hJ2 I⟩
        left_inv := fun I => Subtype.ext (funext fun s => by simp)
        right_inv := fun I => Subtype.ext (funext fun t => by simp) }
    have blo_104 : ∀ I, (J I).1 = E ∘ I.1 ∘ h_loc_2624.symm := fun _ => rfl
    have mat_106 : T.min_115 v' ∘ J = S.min_115 v := by
      funext I
      simp only [Function.comp_apply]
      unfold System.min_115
      rw [← Matrix.det_submatrix_equiv_self h_loc_2624.symm (Matrix.of fun s t => v s (I.1 t))]
      congr 1
      ext s t
      simp [blo_104, hv']
    have hlh : logHeight (S.min_115 v) = logHeight (T.min_115 v') := by
      rw [← mat_106, logHeight_comp_equiv]
    have h_loc_3813 : ∀ b (hb : b ∈ Set.range S.β), fib_104 T.β x' (eB ⟨b, hb⟩) = fib_104 S.β x b := by
      intro b hb
      unfold NumberFieldPolynomials_2.fib_104
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have h_loc_17797 : ∑ t, fib_104 T.β x' (T.β (.inl t)) = ∑ s, fib_104 S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp h_loc_2624]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_loc_19859, h_loc_3813]
    have h_loc_4651 : ∑ b, fib_104 T.β x' b ≤ ∑ b, fib_104 S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, fib_104 T.β x' (eB r)
          = ∑ r : Set.range S.β, fib_104 S.β x r.1 := Finset.sum_congr rfl fun r _ => h_loc_3813 r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), fib_104 S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (fib_104 S.β x)).symm
        _ ≤ ∑ b, fib_104 S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [hlh]
    refine hle.trans ?_
    unfold rhs
    rw [h_loc_17797]
    have h3 := mul_le_mul_of_nonneg_left h_loc_4651 hε
    linarith

theorem exists_bounds_of_admissible_error {d : ℕ} (h_le_6571 : admissible_error_bound {d} fun C L => L + C) : ∃ e C, degree_bound_condition_3 d e C := by
  have key : ∀ (n a c m : ℕ) (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
      (hp : p ∈ bounded_polynomial_systems n a c m), ∃ (e : ℕ) (C : ℝ), derivation_scalar_integrality (System.polynomial_system p hp) d (1 / ((n : ℝ) + 1)) e C :=
    fun n a c m p hp => exists_lipschitz_remainder h_le_6571 _ (by positivity)
  choose E Cb h_loc_9028 using key
  obtain ⟨antilinear_part_eq, h_loc_19195⟩ : ∃ antilinear_part_eq : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → E n a c m p hp ≤ antilinear_part_eq n := by
    refine ⟨fun n => ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_polynomial_index_set n a c m).toFinset.attach,
        E n a c m q.1 ((finite_polynomial_index_set n a c m).mem_toFinset.mp q.2), fun n a c m p hp ha hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (finite_polynomial_index_set n a c m).toFinset =>
      E n a c m q.1 ((finite_polynomial_index_set n a c m).mem_toFinset.mp q.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_attach _ ⟨p, (finite_polynomial_index_set n a c m).mem_toFinset.mpr hp⟩)
  obtain ⟨PeriodGrowthBounds, h_le_1542⟩ : ∃ PeriodGrowthBounds : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → Cb n a c m p hp ≤ (PeriodGrowthBounds n : ℝ) := by
    refine ⟨fun n => ⌈∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_polynomial_index_set n a c m).toFinset.attach,
        |Cb n a c m q.1 ((finite_polynomial_index_set n a c m).mem_toFinset.mp q.2)|⌉₊,
      fun n a c m p hp ha hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (finite_polynomial_index_set n a c m).toFinset =>
      |Cb n a c m q.1 ((finite_polynomial_index_set n a c m).mem_toFinset.mp q.2)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_attach _ ⟨p, (finite_polynomial_index_set n a c m).mem_toFinset.mpr hp⟩)
  refine ⟨antilinear_part_eq, PeriodGrowthBounds, ?_⟩
  intro n σ ν B _ _ _ _ _ _ β ρ hcard h_loc_18716 F _ _ hd x v h0 dif_105 h_loc_16134 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := h_loc_18716 i
        unfold NumberFieldPolynomials_2.projective_point_field_condition at hs
        exact hs.1 }
  obtain ⟨h_loc_2624⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨h_loc_12029⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr h_loc_2624 h_loc_12029).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', h_loc_17569⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr h_loc_2624 h_loc_12029) (ρ (h_loc_12029.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ bounded_polynomial_systems n _ _ _ := by
    rw [bounded_polynomial_systems, Set.mem_setOf_eq]
    intro i
    show NumberFieldPolynomials_2.projective_point_field_condition β' n (ρ' i)
    rw [h_loc_17569 i]
    refine mul_108 _ (restrict_reindex_exponents (Set.range β) eB) (fun l => ?_) (h_loc_18716 (h_loc_12029.symm i))
    have hb : β' (Equiv.sumCongr h_loc_2624 h_loc_12029 l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [transport_exponent_apply, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · rw [if_neg hj, if_neg]
      intro h1
      exact hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
  have hS : derivation_scalar_integrality S d (1 / ((n : ℝ) + 1)) (E n _ _ _ (β', ρ') hp) (Cb n _ _ _ (β', ρ') hp) :=
    derivation_scalar_integrality.rename_sum_coordinates_compatible (S := S) (T := System.polynomial_system (β', ρ') hp) h_loc_2624 h_loc_12029 eB
      (fun l => (hβ' (Equiv.sumCongr h_loc_2624 h_loc_12029 l)).trans
        (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
      (fun i => (h_loc_17569 (h_loc_12029 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply h_loc_12029 i))))
      (by positivity) (h_loc_9028 n _ _ _ (β', ρ') hp)
  have hS' := hS.mono (h_loc_19195 n _ _ _ _ hp (by omega) (by omega) hm)
    (h_le_1542 n _ _ _ _ hp (by omega) (by omega) hm)
  have hx : S.CubicSplittingHeightData x v := ⟨h0, dif_105, h_loc_16134, htan⟩
  exact hS' F hd x v hx

end w_arith.V.number_field_polynomial_relation_1
