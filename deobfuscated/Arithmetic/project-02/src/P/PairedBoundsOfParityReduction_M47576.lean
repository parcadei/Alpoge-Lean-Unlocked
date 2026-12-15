import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace number_field_absolute_value_bound_3

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B)

abbrev paired_bounds_of_parity_reduction : Ideal B := Ideal.span (δ '' (Ideal.span (Set.range δ) : Set B))

lemma mul_derivation_mem_of_mem_span {f : B} (hf : f ∈ Ideal.span (Set.range δ)) (b : B) :
    f * δ b ∈ paired_bounds_of_parity_reduction δ := by
  have h1 : δ (b * f) ∈ paired_bounds_of_parity_reduction δ :=
    Ideal.subset_span ⟨b * f, Ideal.mul_mem_left _ b hf, rfl⟩
  have h2 : δ f ∈ paired_bounds_of_parity_reduction δ := Ideal.subset_span ⟨f, hf, rfl⟩
  have h3 : f * δ b = δ (b * f) - b * δ f := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [h3]
  exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ b h2)

lemma reduced_gram_coordinate_bound : Ideal.span (Set.range δ) * Ideal.span (Set.range δ) ≤ paired_bounds_of_parity_reduction δ := by
  rw [Ideal.mul_le]
  intro r hr s hs
  induction hs using Submodule.span_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact mul_derivation_mem_of_mem_span δ hr b
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hx

lemma lift_differential_mem_of_stable (ω : Ω[B⁄A]) : δ.liftKaehlerDifferential ω ∈ Ideal.span (Set.range δ) := by
  have h : (⊤ : Submodule B Ω[B⁄A]) ≤
      Submodule.comap δ.liftKaehlerDifferential (Ideal.span (Set.range δ)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Derivation.liftKaehlerDifferential_comp_D]
    exact Ideal.subset_span ⟨x, rfl⟩
  exact h Submodule.mem_top

lemma derivation_mem_local_ring (h : mordell_derivation_hypothesis δ) (b : B) : δ b ∈ paired_bounds_of_parity_reduction δ := by
  have : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ)) := h
  have hs : Function.Surjective (algebraMap B (B ⧸ Ideal.span (Set.range δ))) :=
    Ideal.Quotient.mk_surjective
  obtain ⟨y, hy⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange A B _ hs
    ((1 : B ⧸ Ideal.span (Set.range δ)) ⊗ₜ[B] KaehlerDifferential.D A B b)).mp
      (Subsingleton.elim _ _)
  obtain ⟨⟨j, hj⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hy
  have h_mem_362 : j ∈ Ideal.span (Set.range δ) := by
    rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hj
    exact hj
  have he := congrArg
    (TensorProduct.quotTensorEquivQuotSMul (Ω[B⁄A]) (Ideal.span (Set.range δ))) hy
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.eq] at he
  have hle : Ideal.span (Set.range δ) • (⊤ : Submodule B Ω[B⁄A]) ≤
      Submodule.comap δ.liftKaehlerDifferential (paired_bounds_of_parity_reduction δ) := by
    rw [Submodule.smul_le]
    intro r hr n _
    simp only [Submodule.mem_comap, map_smul, smul_eq_mul]
    exact reduced_gram_coordinate_bound δ (Ideal.mul_mem_mul hr (lift_differential_mem_of_stable δ n))
  have h1 := hle he
  simp only [Submodule.mem_comap, map_sub, Derivation.liftKaehlerDifferential_comp_D] at h1
  have h2 : δ j ∈ paired_bounds_of_parity_reduction δ := Ideal.subset_span ⟨j, h_mem_362, rfl⟩
  simpa using Ideal.sub_mem _ h2 h1

lemma filtration_eq_span (h : mordell_derivation_hypothesis δ) : paired_bounds_of_parity_reduction δ = Ideal.span (Set.range δ) := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨x, _, rfl⟩; exact Ideal.subset_span ⟨x, rfl⟩
  · rw [Ideal.span_le]; rintro _ ⟨b, rfl⟩; exact derivation_mem_local_ring δ h b

lemma fg_of_adjoin_ratios_eq_top (hf : Algebra.FiniteType A B) : (Ideal.span (Set.range δ)).FG := by
  classical
  obtain ⟨s, hs⟩ := hf.out
  refine ⟨s.image δ, le_antisymm ?_ ?_⟩
  · apply Submodule.span_mono
    intro x hx
    simp only [Finset.coe_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨y, rfl⟩
  · rw [Ideal.span, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ x hy) (Submodule.smul_mem _ y hx)

end number_field_absolute_value_bound_3

theorem ideal_submodule_criterion : auxiliary_bound_1 := by
  unfold auxiliary_bound_1 number_field_absolute_value_bound_3 derivation_property
  intro _ A B _ _ _ δ hf h
  have hfg : (Submodule.span B (δ '' (Ideal.span (Set.range δ) : Set B))).FG := by
    have := number_field_absolute_value_bound_3.fg_of_adjoin_ratios_eq_top δ hf
    rw [← number_field_absolute_value_bound_3.filtration_eq_span δ h] at this
    exact this
  obtain ⟨t, ht, hlo_136⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hpre : ∀ x : t, ∃ u ∈ Ideal.span (Set.range δ), δ u = x :=
    fun x => ht (Finset.mem_coe.mpr x.2)
  choose u hu h_le_4667 using hpre
  refine ⟨t.card, u ∘ t.equivFin.symm, fun l => hu _, ?_⟩
  have hrange : Set.range (fun l => δ ((u ∘ t.equivFin.symm) l)) = (t : Set B) := by
    ext y
    constructor
    · rintro ⟨l, rfl⟩
      simp only [Function.comp, h_le_4667]
      exact (t.equivFin.symm l).2
    · intro hy
      refine ⟨t.equivFin ⟨y, hy⟩, ?_⟩
      simp [h_le_4667]
  rw [hrange, ← number_field_absolute_value_bound_3.filtration_eq_span δ h]
  exact hlo_136.symm

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
