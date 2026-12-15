import P.ExplicitInequalities_M68327
import P.MultidegreeRename_M55100

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion

open Classical in
private theorem system_transport_of_rename {S T : System} (h_loc_2624 : S.σ ≃ T.σ) (h_loc_12029 : S.ν ≃ T.ν)
    (eB : Set.range S.β ≃ T.B) (hβ : ∀ l, T.β (Equiv.sumCongr h_loc_2624 h_loc_12029 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (h_loc_12029 i) = rename (Equiv.sumCongr h_loc_2624 h_loc_12029) (S.ρ i)) {Λ : Set (S.σ ⊕ S.ν)}
    {Λ' : Set (T.σ ⊕ T.ν)} (hΛ : ∀ l, Equiv.sumCongr h_loc_2624 h_loc_12029 l ∈ Λ' ↔ l ∈ Λ) {𝒟 : Set ℕ} {a b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) {e : ℕ} {C : ℕ → ℝ}
    (hT : ∀ (F : Type) [Field F] [NumberField F] (x : T.σ ⊕ T.ν → F) (v : T.σ → T.σ ⊕ T.ν → F),
      finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ', x l ≠ 0) → T.CubicSplittingHeightData x v → T.Exceptional_1 e x ∨
        system_height_weight T Λ' x v ≤ ∑ s, fib_104 T.β x (T.β (.inl s)) + ε * ∑ k, fib_104 T.β x k +
          affine_ratio_height T.β Λ' x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|))
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (hd : finrank ℚ F ∈ 𝒟) (hx : ∀ l ∈ Λ, x l ≠ 0) (hyp : S.CubicSplittingHeightData x v) : S.Exceptional_1 e x ∨
      system_height_weight S Λ x v ≤ ∑ s, fib_104 S.β x (S.β (.inl s)) + ε * ∑ k, fib_104 S.β x k +
        affine_ratio_height S.β Λ x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|) := by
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
  obtain ⟨h0, dif_105, h_loc_16134, htan⟩ := hyp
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
  have h_ne_zero_1237 : ∀ l ∈ Λ', x' l ≠ 0 := by
    intro l hl
    rw [hx', Function.comp_apply]
    exact hx _ ((hΛ _).mp (by rwa [Equiv.apply_symm_apply]))
  rcases hT F x' v' hd h_ne_zero_1237 h_loc_6446 with ⟨H, eva_108, hs, hz⟩ | hle
  · left
    have hL : ∀ t, extend_exponents_by_zero S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (h_loc_2624.symm t))) 1 := by
      intro t
      funext b
      rw [extend_exponent_by_zero_apply, h_iff_20]
      by_cases hb : b ∈ Set.range S.β
      · simp only [hb, ↓reduceDIte, Pi.single_apply, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · have eva_108 : b ≠ S.β (.inl (h_loc_2624.symm t)) := fun h => hb (h ▸ Set.mem_range_self _)
        simp only [hb, ↓reduceDIte, Pi.single_apply, eva_108, ↓reduceIte]
    refine ⟨rename h_loc_2624.symm H, fun h => eva_108 (rename_injective _ h_loc_2624.symm.injective (by rw [h, map_zero])),
      mul_108 h_loc_2624.symm (extend_exponents_by_zero S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ h_loc_2624.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', h_loc_10992]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → T.β ∘ (E ∘ I ∘ h_loc_2624.symm) = T.β ∘ Sum.inl := by
      intro I hI
      funext t
      have h1 := congrFun hI (h_loc_2624.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, h_iff_20]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : T.σ → T.σ ⊕ T.ν, T.β ∘ I = T.β ∘ Sum.inl → S.β ∘ (E.symm ∘ I ∘ h_loc_2624) = S.β ∘ Sum.inl := by
      intro I hI
      funext s
      have h1 := congrFun hI (h_loc_2624 s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I (h_loc_2624 s)), h_loc_19859] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} ≃
        {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) // T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} :=
      { toFun := fun p => ⟨(E ∘ p.1.1 ∘ h_loc_2624.symm, E ∘ p.1.2 ∘ h_loc_2624.symm), hJ1 _ p.2.1, hJ1 _ p.2.2⟩
        invFun := fun p => ⟨(E.symm ∘ p.1.1 ∘ h_loc_2624, E.symm ∘ p.1.2 ∘ h_loc_2624), hJ2 _ p.2.1, hJ2 _ p.2.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext (funext fun s => by simp) (funext fun s => by simp))
        right_inv := fun p => Subtype.ext (Prod.ext (funext fun t => by simp) (funext fun t => by simp)) }
    have h_loc_8800 : (fun p : {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) //
        T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} => jacobian_minor Λ' x' v' p.1.1 p.1.2) ∘ J =
        fun p => jacobian_minor Λ x v p.1.1 p.1.2 := by
      funext p
      simp only [Function.comp_apply, J, Equiv.coe_fn_mk]
      unfold jacobian_minor
      congr 1
      · rw [← Matrix.det_submatrix_equiv_self h_loc_2624.symm (Matrix.of fun s t => v s (p.1.1 t))]
        congr 1
        ext s t
        simp [hv']
      · refine (Finset.prod_congr rfl fun t _ => ?_).trans (Equiv.prod_comp h_loc_2624.symm
          fun s => if p.1.1 s ∈ Λ then x (p.1.2 s) / x (p.1.1 s) else 1)
        simp only [Function.comp_apply, hΛ, hx', Equiv.symm_apply_apply]
    have h_le_3312 : system_height_weight S Λ x v = system_height_weight T Λ' x' v' := by
      unfold system_height_weight
      rw [← h_loc_8800, logHeight_comp_equiv]
    have h_loc_23654 : affine_ratio_height T.β Λ' x' = affine_ratio_height S.β Λ x := by
      unfold affine_ratio_height
      refine finsum_congr fun w => ?_
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E.symm l, (hΛ _).mp (by rwa [Equiv.apply_symm_apply]), E.symm l', ?_, by simpa [hx'] using hw⟩
        rw [hβ' l', hβ' l] at hb
        simpa using congrArg Subtype.val (eB.injective hb)
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E l, (hΛ l).mpr hl, E l', ?_, by simpa [hx'] using hw⟩
        rw [hβ, hβ]
        simp only [hb]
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
    rw [h_le_3312, ← h_loc_23654]
    refine hle.trans ?_
    rw [h_loc_17797]
    have h3 := mul_le_mul_of_nonneg_left h_loc_4651 hε
    linarith

theorem number_field_polynomial_condition_93 : witt_polynomial_condition_3 := by
  classical
  intro 𝒟 a b h
  have key : ∀ (n r c m : ℕ) (p : (Fin r ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin r ⊕ Fin c) ℤ))
      (hp : p ∈ bounded_polynomial_systems n r c m) (Λ : Finset (Fin r ⊕ Fin c)),
      good_specialization_condition (System.polynomial_system p hp) (Λ : Set (Fin r ⊕ Fin c)) 𝒟 a b (1 / ((n : ℝ) + 1)) fun _ _ _ => True :=
    fun n r c m p hp Λ => h _ _ _ (by positivity)
  unfold good_specialization_condition at key
  choose E Cb h_loc_9028 using key
  obtain ⟨antilinear_part_eq, h_loc_19195⟩ : ∃ antilinear_part_eq : ℕ → ℕ, ∀ n r c m p hp Λ, r ≤ n → c ≤ n → m ≤ n → E n r c m p hp Λ ≤ antilinear_part_eq n := by
    refine ⟨fun n => ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_polynomial_index_set n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        E n r c m q.1 ((finite_polynomial_index_set n r c m).mem_toFinset.mp q.2) Λ, fun n r c m p hp Λ hr hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (finite_polynomial_index_set n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), E n r c m q.1 ((finite_polynomial_index_set n r c m).mem_toFinset.mp q.2) Λ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨p, (finite_polynomial_index_set n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => E n r c m p hp Λ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Λ)
  obtain ⟨PeriodGrowthBounds, h_le_1542⟩ : ∃ PeriodGrowthBounds : ℕ → ℕ → ℕ, ∀ n r c m p hp Λ d, r ≤ n → c ≤ n → m ≤ n →
      Cb n r c m p hp Λ d ≤ (PeriodGrowthBounds n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_polynomial_index_set n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        |Cb n r c m q.1 ((finite_polynomial_index_set n r c m).mem_toFinset.mp q.2) Λ d|⌉₊,
      fun n r c m p hp Λ d hr hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (finite_polynomial_index_set n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), |Cb n r c m q.1 ((finite_polynomial_index_set n r c m).mem_toFinset.mp q.2) Λ d|)
      (fun _ _ => by positivity) (Finset.mem_attach _ ⟨p, (finite_polynomial_index_set n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => |Cb n r c m p hp Λ d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ Λ)
  refine ⟨antilinear_part_eq, PeriodGrowthBounds, ?_⟩
  intro n σ ν L _ _ _ _ _ _ β ρ Λ _ hcard h_loc_18716 F _ _ x v hd hx h0 dif_105 h_loc_16134 htan
  let S : System :=
    { σ := σ, ν := ν, B := L, β := β, ρ := ρ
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
    rw [bounded_polynomial_systems, Set.mem_ofPred_eq]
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
    · have hj' : (eB.symm j).1 ≠ β l := fun h1 => hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
      simp only [hj, hj', ↓reduceIte]
  let h_loc_9627 : Finset (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) :=
    Finset.univ.filter fun l => (Equiv.sumCongr h_loc_2624 h_loc_12029).symm l ∈ Λ
  have hΛ : ∀ l, Equiv.sumCongr h_loc_2624 h_loc_12029 l ∈ (h_loc_9627 : Set _) ↔ l ∈ Λ := fun l => by
    simp only [h_loc_9627, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  have hS := system_transport_of_rename (S := S) (T := System.polynomial_system (β', ρ') hp) h_loc_2624 h_loc_12029 eB
    (fun l => (hβ' (Equiv.sumCongr h_loc_2624 h_loc_12029 l)).trans
      (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
    (fun i => (h_loc_17569 (h_loc_12029 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply h_loc_12029 i))))
    hΛ (by positivity) (fun F _ _ x v hd hx hyp => (h_loc_9028 n _ _ _ (β', ρ') hp h_loc_9627 F x v hd hx hyp trivial))
    F x v hd hx ⟨h0, dif_105, h_loc_16134, htan⟩
  rcases hS with ⟨H, eva_108, hs, hz⟩ | hle
  · exact Or.inl ⟨H, eva_108, projective_point_field_condition_mono_1 (h_loc_19195 n _ _ _ _ hp h_loc_9627 (by omega) (by omega) hm) hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hC := h_le_1542 n _ _ _ _ hp h_loc_9627 (finrank ℚ F) (by omega) (by omega) hm
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have hL := Real.log_nonneg hD
    have h_loc_23187 : 0 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC h_loc_23187
    push_cast
    dsimp only [S]
    linarith

end w_arith.witt_homogeneous_certificate
