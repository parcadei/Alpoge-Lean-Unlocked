import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



section
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem empty_characters_iff_laurent_approximation
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : character_expansion_condition m χ η ↔ laurent_approximation m A η := by
  unfold character_expansion_condition laurent_approximation
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem empty_character_bound_iff
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : character_family_height_bound m χ h ↔ laurent_subalgebra_height_bound m A h := by
  unfold character_family_height_bound laurent_subalgebra_height_bound
  simp only [empty_characters_iff_laurent_approximation]

theorem character_bound_equiv_of_eq {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    character_family_height_bound m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      character_family_height_bound m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem uniform_mordell_bound_of_pair {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.uniform_mordell_bound_1 S) : P.C.uniform_mordell_bound_1 S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem mem_valuation_subring_iff_finite_place_le_one
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem uniform_mordell_bound_empty_pair
    (G : ValuationGrowthHypotheses) {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.uniform_mordell_bound_1 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).uniform_mordell_bound_1 S := fun l hl => by
  have := ((G.residue_field_specialization F C x (FinitePlace.mk l) _ (mem_valuation_subring_iff_finite_place_le_one l)).1).mp
    (hS l hl)
  simpa [Pair.prime_field_compatibility] using this

theorem point_ext_of_image_eq
    (pow_100 : archimedean_comparison_condition) {E : Type} [Field E] {C' : SmoothCurve_1 E}
    {x' z : C'.FieldValuedPoint} (h : x'.exists_balanced_affine_rescaling = z.exists_balanced_affine_rescaling) : x' = z :=
  (pow_100 E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem point_projection_equiv
    {F E : Type} [Field F] [Field E] {C : SmoothCurve_1 F} {C' : SmoothCurve_1 E}
    {p : C'.X ⟶ C.X} {e : C.FieldValuedPoint → C'.FieldValuedPoint} (hpe : ∀ x, p ⁻¹' {x.exists_balanced_affine_rescaling} = {(e x).exists_balanced_affine_rescaling})
    (x : C.FieldValuedPoint) : p (e x).exists_balanced_affine_rescaling = x.exists_balanced_affine_rescaling := by
  have h : (e x).exists_balanced_affine_rescaling ∈ p ⁻¹' {x.exists_balanced_affine_rescaling} := by rw [hpe]; rfl
  simpa using h

theorem fiber_point_eq_of_equiv
    {F E : Type} [Field F] [Field E] {C : SmoothCurve_1 F} {C' : SmoothCurve_1 E}
    {p : C'.X ⟶ C.X} {e : C.FieldValuedPoint → C'.FieldValuedPoint} (hpe : ∀ x, p ⁻¹' {x.exists_balanced_affine_rescaling} = {(e x).exists_balanced_affine_rescaling})
    (x : C.FieldValuedPoint) {z : C'.X} (hz : p z = x.exists_balanced_affine_rescaling) : z = (e x).exists_balanced_affine_rescaling := by
  have h : z ∈ p ⁻¹' {x.exists_balanced_affine_rescaling} := hz
  rw [hpe] at h
  exact h

theorem preimage_range_of_fiber_equiv
    {F E : Type} [Field F] [Field E] {C : SmoothCurve_1 F} {C' : SmoothCurve_1 E}
    {p : C'.X ⟶ C.X} {e : C.FieldValuedPoint → C'.FieldValuedPoint} (hpe : ∀ x, p ⁻¹' {x.exists_balanced_affine_rescaling} = {(e x).exists_balanced_affine_rescaling})
    {n : ℕ} (y : Fin n → C.FieldValuedPoint) :
    p ⁻¹' Set.range (fun i => (y i).exists_balanced_affine_rescaling) = Set.range fun i => (e (y i)).exists_balanced_affine_rescaling := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem character_extension_compatibility {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = exists_countable_compatible_extension A E)
    (χ : Fin n → A →ₐ[F] F) (h_arg_4769 : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      h_arg_4769 i c' = algebraMap F E (χ i c)) :
    compatible_character_extensions χ (fun i => (h_arg_4769 i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem extended_character_apply
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = exists_countable_compatible_extension A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → exists_countable_compatible_extension A E →ₐ[E] E) (hs : compatible_character_extensions χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem height_bound_of_zero_marked_bound
    (G : ValuationGrowthHypotheses) (h_arg_9330 : archimedean_comparison_condition) (bounded_weighted_family_estimate : curve_base_change_condition)
    (ope_100 : sharp_mordell_conjecture_6) {g r : ℕ} {a b B : ℝ}
    (hc : sharp_mordell_bound_with_three_real_params g 0 r a b B) : uniform_bound_with_two_nat_three_real_params g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, h_mem_588⟩ := bounded_weighted_family_estimate F E C
  obtain ⟨-, e, hpe, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_mem_588 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.residue_degree_eq_finrank_of_surjective]) hbc (point_projection_equiv hpe x)
      (uniform_mordell_bound_empty_pair G C x hS) m hm
  rw [← hreg, ← empty_character_bound_iff m (fun i => i.elim0)]
  refine (ope_100 E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.FieldValuedPoint).exists_balanced_affine_rescaling) := by
    simp
  rw [hT] at key
  exact key

theorem zero_marked_bound_of_height_bound
    (G : ValuationGrowthHypotheses) (pow_100 : archimedean_comparison_condition) (bounded_weighted_family_estimate : curve_base_change_condition) (ope_100 : sharp_mordell_conjecture_6)
    {g r : ℕ} {a b B : ℝ}
    (hw : uniform_bound_with_two_nat_three_real_params g r a b B) : sharp_mordell_bound_with_three_real_params g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard exists_weighted_homogeneous_monic_relation hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.valuation_field_data F P.C).1 P.x
  obtain ⟨-, e, hpe, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := (bounded_weighted_family_estimate F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad P.x j hj
  obtain rfl : x' = e P.x := point_ext_of_image_eq pow_100
    (fiber_point_eq_of_equiv hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (uniform_mordell_bound_of_pair hS) m hm
  rw [← hreg, ← empty_character_bound_iff m (fun i => i.elim0)] at key
  have := (ope_100 E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.FieldValuedPoint).exists_balanced_affine_rescaling) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem valuation_bound_of_shifted_condition
    (G : ValuationGrowthHypotheses) (pow_100 : archimedean_comparison_condition) (bounded_weighted_family_estimate : curve_base_change_condition) (ope_100 : sharp_mordell_conjecture_6)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : sharp_mordell_bound_with_three_real_params g n r (1 + a) (1 + a) B) : uniform_error_estimate g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj h_inj_44 hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, h_mem_588⟩ := bounded_weighted_family_estimate F E P.C
  obtain ⟨-, e, hpe, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_mem_588 C' p hbc
  obtain ⟨j', hj', hreg, com_102⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad P.x j hj
  obtain ⟨ev, exi_115⟩ := G.values E C' (e P.x) j' hj'
  have eva_108 : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := point_projection_equiv hpe (y i)
    rw [h, point_projection_equiv hpe P.x] at h1
    apply P.off
    have h2 : P.x.exists_balanced_affine_rescaling ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, BoundedPowerSeriesSum j' (e (y i)) (ev ⟨e (y i), eva_108 i⟩) := fun i =>
    (exi_115 ⟨e (y i), eva_108 i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), eva_108 i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    character_extension_compatibility hreg χ _ fun i => (com_102 (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [character_bound_equiv_of_eq]
  refine (ope_100 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((pow_100 F P n).2).mpr ⟨y, h_inj_44, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (point_projection_equiv hpe P.x) hS m hm
  rw [hΔ, preimage_range_of_fiber_equiv hpe] at key
  exact key

theorem shifted_condition_of_valuation_bound
    (G : ValuationGrowthHypotheses) (pow_100 : archimedean_comparison_condition) (bounded_weighted_family_estimate : curve_base_change_condition) (ope_100 : sharp_mordell_conjecture_6)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : uniform_error_estimate g n r a B) : sharp_mordell_bound_with_three_real_params g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard exists_weighted_homogeneous_monic_relation hbc hx hS m hm
  obtain ⟨y, h_inj_44, hΔ⟩ := ((pow_100 F P n).2).mp ⟨hcard, exists_weighted_homogeneous_monic_relation⟩
  obtain ⟨j, hj⟩ := (G.valuation_field_data F P.C).1 P.x
  obtain ⟨ev, exi_115⟩ := G.values F P.C P.x j hj
  have eva_108 : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.exists_balanced_affine_rescaling ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, BoundedPowerSeriesSum j (y i) (ev ⟨y i, eva_108 i⟩) := fun i =>
    (exi_115 ⟨y i, eva_108 i⟩ _).mpr rfl
  obtain ⟨χ', h_loc_19963, hle⟩ := hp F E P j y _ S hr hg hj h_inj_44 hΔ hχ hS
  obtain ⟨-, e, hpe, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := (bounded_weighted_family_estimate F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, com_102⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad P.x j hj
  obtain rfl : x' = e P.x := point_ext_of_image_eq pow_100
    (fiber_point_eq_of_equiv hpe P.x hx)
  have hχ' : ∀ i, BoundedPowerSeriesSum j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (com_102 (y i) _ _ (hχ i)).mpr
      (extended_character_apply hreg (fun i => ev ⟨y i, eva_108 i⟩) χ' h_loc_19963 i)
  have := (ope_100 E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((character_bound_equiv_of_eq hreg χ' _).mpr (hle m hm))
  rw [hΔ, preimage_range_of_fiber_equiv hpe]
  exact this

end

theorem dedekind_field_principle : reduction_condition_6 := fun G pow_100 bounded_weighted_family_estimate ope_100 _ _ _ _ _ =>
  ⟨⟨height_bound_of_zero_marked_bound G pow_100 bounded_weighted_family_estimate ope_100,
      zero_marked_bound_of_height_bound G pow_100 bounded_weighted_family_estimate ope_100⟩,
    fun _ => ⟨valuation_bound_of_shifted_condition G pow_100 bounded_weighted_family_estimate ope_100,
      shifted_condition_of_valuation_bound G pow_100 bounded_weighted_family_estimate ope_100⟩⟩

end w_arith.SmoothCurve_1
