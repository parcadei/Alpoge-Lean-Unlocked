module
public import P.EffectiveFormBoundMono_M96116
public import P.FgAdjoinAndIsTranscendenceBasis_M36186

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module MvPolynomial w_arith.V.EffectiveForm_1 ProperIntegralSchemeData

private theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem quot_of_size_mono {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : Quo_100 g w x) (hg : g ≤ g') : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, hab⟩ := h
  exact ⟨a, b, effective_form_bound_mono ha hg, effective_form_bound_mono hb hg, eva_108, hab⟩

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : Alg_102 g w x) (hg : g ≤ g') : Alg_102 g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, hz⟩

private theorem exists_bounded_coordinate_polynomial {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded_1 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem exterior_eq_smul_of_spanning {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (wed_100 : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have hlo_136 := exteriorPower.ιMulti_family_span_of_span (n := n) K wed_100
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have local_valuation_transfer_of_variable_family := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [local_valuation_transfer_of_variable_family]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [hlo_136, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem geometric_intermediate_field_estimate : number_field_extension_bound := by
  intro h_loc_22298 h_loc_5254 _ h_le_822 h_inj_100 k _ _ V D hD N ω
  obtain ⟨d⟩ := h_loc_22298 k V D hD
  obtain ⟨T, hind, halg, hlo_136⟩ := exists_independent_homogeneous_coordinates h_loc_5254 V d.θ d.adjoin_range_eq_top
  obtain ⟨t, u, hu⟩ := exists_finite_ideal_sheaf_family h_le_822 h_inj_100 V D hD
  choose gb hgb using halg
  choose is_unit_det_of_mem_group hgu using fun l => exists_quotient_of_adjoin_eq_top d.adjoin_range_eq_top (u l)
  choose f hf using fun i => exterior_eq_smul_of_spanning _ hlo_136 (ω i)
  choose invariant_eq_prod_one_sub_sq hgf using fun i => exists_quotient_of_adjoin_eq_top d.adjoin_range_eq_top (f i)
  choose gp hgp using fun j => exists_bounded_coordinate_polynomial (d.g j)
  have nonarchimedean_sum_le_of_forall_le_1 {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, is_unit_det_of_mem_group l + ∑ i, invariant_eq_prod_one_sub_sq i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => alg_111 (hgb b) ?_, fun j => effective_form_bound_mono (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => quot_of_size_mono (hgu l) ?_, hu⟩,
      fun i => ⟨f i, quot_of_size_mono (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := nonarchimedean_sum_le_of_forall_le_1 gb b
    omega
  · have := nonarchimedean_sum_le_of_forall_le_1 gp j
    omega
  · omega
  · omega
  · have := nonarchimedean_sum_le_of_forall_le_1 is_unit_det_of_mem_group l
    omega
  · have := nonarchimedean_sum_le_of_forall_le_1 invariant_eq_prod_one_sub_sq i
    omega

end w_arith.V.SchemeSetting_1
