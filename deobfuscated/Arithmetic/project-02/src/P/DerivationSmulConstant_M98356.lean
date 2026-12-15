import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace IntermediateFieldIntegrality_4

open IntermediateField
open scoped Classical

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] (i : k →+* k') (j : F →+* F')

theorem derivation_smul_constant {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'} (hD : CompatibleReductionLift d' D)
    (hj : ∀ a, D (j a) = 0) (c : k') (a : F) : D (c • j a) = d' c • j a := by
  rw [Algebra.smul_def, Derivation.leibniz, hj, hD, smul_zero, zero_add, smul_eq_mul,
    Algebra.smul_def, mul_comm]

theorem derivation_linear_combination {ι : Type} (v : ι → F) {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'}
    (hD : CompatibleReductionLift d' D) (hj : ∀ a, D (j a) = 0) (c : ι →₀ k') :
    D (Finsupp.linearCombination k' (j ∘ v) c) =
      Finsupp.linearCombination k' (j ∘ v) (Finsupp.mapRange d' (map_zero d') c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => derivation_smul_constant j hD hj _ _

theorem mem_range_of_derivations_vanish [CharZero k] [IsAlgClosed k] (h_loc_4808 : ideal_bound_condition_2) {c : k'}
    (hc : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) → d' c = 0) : c ∈ Set.range i := by
  let _ := i.toAlgebra
  have halg : IsAlgebraic k c := ((h_loc_4808 k k').2 c).2 hc
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible (k := k)
    (minpoly.irreducible halg.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one (A := k) (x := c) h1
  exact ⟨y, hy⟩

variable {i j}

theorem linear_combination_mem_range {ι : Type} (v : ι → F)
    (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)) (c : ι →₀ k')
    (h : ∀ s, c s ∈ Set.range i) : Finsupp.linearCombination k' (j ∘ v) c ∈ Set.range j := by
  choose e he using h
  refine ⟨∑ s ∈ c.support, algebraMap k F (e s) * v s, ?_⟩
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hc, he, Algebra.smul_def]
  rfl

theorem adjoin_mem_linear_combination {ι : Type} (v : ι → F)
    (hlo_136 : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v))) {x : F'}
    (hx : x ∈ Algebra.adjoin k' (Set.range j)) :
    x ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)) := by
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin k' (Set.range j)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  refine Submodule.span_le.2 ?_ hx'
  intro y hy
  have nonvanishing_on_closed_ball_of_frequently : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j.toMonoidHom := by
    rw [Submonoid.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := nonvanishing_on_closed_ball_of_frequently hy
  exact hlo_136 a

theorem descent_of_linear_independent [CharZero k] [IsAlgClosed k] {ι : Type} (v : ι → F)
    (h_loc_4808 : ideal_bound_condition_2) (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a))
    (hgen : adjoin k' (Set.range j) = ⊤) (hli : LinearIndependent k' (j ∘ v))
    (hlo_136 : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)))
    (hlift : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) →
      ∃ D : Derivation ℤ F' F', CompatibleReductionLift d' D ∧ ∀ a, D (j a) = 0)
    (f : F') (hf : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), CompatibleReductionLift d' D →
      (∀ a, D (j a) = 0) → D f = 0) : f ∈ Set.range j := by
  have hinj : Function.Injective (Finsupp.linearCombination k' (j ∘ v)) := hli
  have hconst : ∀ p : ι →₀ k', (∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'),
      CompatibleReductionLift d' D → (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) p) = 0) →
      Finsupp.linearCombination k' (j ∘ v) p ∈ Set.range j := by
    intro p hp
    refine linear_combination_mem_range v hc p fun s => mem_range_of_derivations_vanish i h_loc_4808 fun d' hd' => ?_
    obtain ⟨D, hD, h_le_2821⟩ := hlift d' hd'
    have h0 := hp d' D hD h_le_2821
    rw [derivation_linear_combination j v hD h_le_2821] at h0
    have h1 := hinj (h0.trans (map_zero _).symm)
    simpa using DFunLike.congr_fun h1 s
  obtain ⟨r, hr, s, hs, hfx⟩ := mem_adjoin_iff_div.1 (hgen ▸ mem_top : f ∈ adjoin k' (Set.range j))
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hfx, hs0, div_zero, map_zero]⟩
  obtain ⟨q₀, hq₀⟩ := adjoin_mem_linear_combination v hlo_136 hs
  obtain ⟨p₀, hp₀⟩ := adjoin_mem_linear_combination v hlo_136 hr
  have hex : ∃ n, ∃ p q : ι →₀ k', Finsupp.linearCombination k' (j ∘ v) q ≠ 0 ∧
      f * Finsupp.linearCombination k' (j ∘ v) q = Finsupp.linearCombination k' (j ∘ v) p ∧
      q.support.card = n :=
    ⟨_, p₀, q₀, hq₀ ▸ hs0, by rw [hq₀, hp₀, hfx, div_mul_cancel₀ r hs0], rfl⟩
  obtain ⟨p, q, tan_101, hpq, hn⟩ := Nat.find_spec hex
  have h_ne_zero_80 : q ≠ 0 := by
    rintro rfl
    exact tan_101 (map_zero _)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, q s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne_zero_80 (Finsupp.ext h)
  have hu : (q s₀)⁻¹ ≠ 0 := inv_ne_zero hs₀
  have h_ne_zero_1227 : Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero hu tan_101
  have hpq' : f * Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) =
      Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • p) := by
    rw [map_smul, map_smul, mul_smul_comm, hpq]
  have hsupp : ((q s₀)⁻¹ • q).support = q.support := Finsupp.support_smul_eq hu
  have h_loc_17846 : ((q s₀)⁻¹ • q) s₀ = 1 := by
    rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hs₀]
  have h_loc_5765 : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), CompatibleReductionLift d' D →
      (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q)) = 0 := by
    intro d' D hD h_le_2821
    by_contra eva_108
    have h1 := congrArg D hpq'
    rw [Derivation.leibniz, hf d' D hD h_le_2821, smul_zero, add_zero, smul_eq_mul] at h1
    rw [derivation_linear_combination j v hD h_le_2821] at eva_108 h1
    rw [derivation_linear_combination j v hD h_le_2821] at h1
    have hlt : (Finsupp.mapRange d' (map_zero d') ((q s₀)⁻¹ • q)).support.card <
        Nat.find hex := by
      rw [← hn, ← hsupp]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset Finsupp.support_mapRange).2 ⟨s₀, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, h_loc_17846]
        exact one_ne_zero
      · rw [Finsupp.mem_support_iff, not_not, Finsupp.mapRange_apply, h_loc_17846,
          Derivation.map_one_eq_zero]
    exact Nat.find_min hex hlt ⟨_, _, eva_108, h1, rfl⟩
  obtain ⟨a, ha⟩ := hconst _ h_loc_5765
  obtain ⟨a', ha'⟩ := hconst ((q s₀)⁻¹ • p) fun d' D hD h_le_2821 => by
    rw [← hpq', Derivation.leibniz, hf d' D hD h_le_2821, h_loc_5765 d' D hD h_le_2821, smul_zero, smul_zero,
      add_zero]
  refine ⟨a' / a, ?_⟩
  rw [map_div₀, ha, ha', ← hpq', mul_div_cancel_right₀ _ h_ne_zero_1227]

end IntermediateFieldIntegrality_4

open IntermediateFieldIntegrality_4 in
theorem integral_polynomial_criterion_3 : polynomial_bound_of_height_interpolation := by
  unfold polynomial_bound_of_height_interpolation intermediate_field_polynomial_bound_14
  intro _ h_loc_4808 hA k F k' F' _ _ _ hF _ _ _ _ i j hE f hf
  have := hF.is_alg_closed
  have := hF.field_identity_eq
  obtain ⟨-, -, -, hli, -, -, -, has_deriv_at_radial_eval⟩ := hA k F k' F' i j hE
  set b := Module.Basis.ofVectorSpace k F
  refine descent_of_linear_independent b h_loc_4808 hE.comm hE.gen (hli _ _ b.linearIndependent) ?_ ?_ f hf
  · intro a
    rw [Finsupp.range_linearCombination]
    have h := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← h, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Algebra.smul_def, map_mul, hE.comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro d' hd'
    obtain ⟨D, hD, h_le_2821⟩ := has_deriv_at_radial_eval 0 0 d' (fun c => by simp) (fun c => by simp [hd'])
    exact ⟨D, hD, fun a => by simp [h_le_2821]⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
