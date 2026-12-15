module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378
public import P.HomogeneousAdditionBaseChange_M03936

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace fiber_difference_membership

theorem linear_independent_of_identity_minor {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem card_le_of_independent_in_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (wed_100 : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v wed_100 (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem adjoin_generators_bound {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := L) hξ
  obtain ⟨b, -⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, commuting_matrix_polynomial_relation⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range W)
  have htm : t ≤ m := by
    refine card_le_of_independent_in_span (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [commuting_matrix_polynomial_relation _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have h_loc_16964 : m ≤ r := by
    refine card_le_of_independent_in_span (K := M) (v := fun s a => algebraMap L M (e s a))
      (linear_independent_of_identity_minor (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans h_loc_16964

theorem map_mem_span_range_3 {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (wed_100 : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 wed_100
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem homogeneous_coefficients_base_change (ω : HomogeneousCoefficientSystem ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (transcendence_basis_scaled_option : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value_1 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.value_1 a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := intermediate_field_condition_108.derivation_eq_sum_partial_1 (M := M) hy bas transcendence_basis_scaled_option D
  have hsum : (fun a => ω.value_1 a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.value_1 a o ξ (bas t)) := by
    funext a
    simp only [HomogeneousCoefficientSystem.value_1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => intermediate_field_condition_108.aeval_alg_hom_apply (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => parabolic_lie_automorphism_exp_of_nilpotent_ad (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem homogeneous_addition_base_change {ω : HomogeneousCoefficientSystem ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ)
    {P : G.FieldValuedPoint K} {p : G.FieldValuedPoint E} (h : P.Specialises_1 E p) :
    P.Specialises_1 E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k E K') (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p)
  obtain ⟨u, -, hrep⟩ := hm.exists_nonzero_smul_of_common_image (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (G.map hρ (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : SmoothHomogeneousPresentation) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem exists_derivation_iff_mem {P : S.G.FieldValuedPoint K} {δ : S.G.FieldValuedPoint L} (dependent_of_height_axioms : S.ThetaRelationEmbedding P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (homogeneous_pred : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.point_derivation_coordinate D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.point_derivation_coordinate D' δ a = 0 := by
    intro D' i
    refine dependent_of_height_axioms (lam i) (fun v wed_100 => ?_) D'
    have h1 := (homogeneous_pred S.E v).2 (by simpa using (hN v).1 wed_100)
    simpa only [smul_eq_mul] using h1 i
  have wed_100 := (S.exists_derivation_iff_mem_span j (fun _ : Unit => δ)
    (fun _ => S.point_derivation_coordinate D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) wed_100
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (homogeneous_pred M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem specialises_sub_const {P : S.G.FieldValuedPoint K} {δ : S.G.FieldValuedPoint L} (hgen : S.projective_polynomial_condition P) (dependent_of_height_axioms : S.ThetaRelationEmbedding P δ)
    {c c' : S.G.FieldValuedPoint S.E} (hc : δ.Specialises_1 S.E c) (hc' : δ.Specialises_1 S.E c') :
    (P - S.const K c).Specialises_1 S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, h_loc_18392⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, homogeneous_pred⟩ := S.exists_span_description_at_point P
  obtain ⟨n, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := K) h_loc_18392
  obtain ⟨bas, transcendence_basis_scaled_option⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K L
  have hci : S.ω.projective_chart_condition_1 o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (intermediate_field_condition_108.aeval_alg_hom_apply (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have h_loc_21868 : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.value_1 a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have wed_100 : ∀ a, S.ω.value_1 a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.sum_assignment_terms S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.value_1 a o ξ D) := by
      funext a
      rw [wed_100 a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      map_mem_span_range_3 i _ (homogeneous_coefficients_base_change S.ω o ξ hy (fun t => bas t) transcendence_basis_scaled_option (AlgHom.id S.E K) D)
  have h_loc_18133 : P.Specialises_1 S.E P := fun _ _ _ h => h
  have S1 := S.G.field_point_specialization_comparison S.homogeneous i j hi h_loc_18133 (homogeneous_addition_base_change (K' := K) S.G S.homogeneous hc)
  have paired_coordinate_locus_1 := S.G.field_point_specialization_comparison S.homogeneous i j hi h_loc_18133 (homogeneous_addition_base_change (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, h_lt_315, hx, h_loc_23814, hxc, -⟩ := S1.exists_siegel_combination_matrix S.homogeneous
  have h_ne_58 : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← h_loc_18392]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let modular_invariant_identity : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let analytic_relation_fraction : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).BaseChangeCompatibility
        fun l => (F.val.restrictScalars S.k) (modular_invariant_identity l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).BaseChangeCompatibility
        fun l => (F.val.restrictScalars S.k) (analytic_relation_fraction l) :=
      S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (-c))
    obtain ⟨z, hz, -⟩ := S.G.base_change_compatibility_1 (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) modular_invariant_identity analytic_relation_fraction hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, h_loc_25149⟩ := hz.exists_nonzero_smul_of_common_image hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun h_loc_25149 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_loc_25149 l]
    exact mul_mem huF (z l).2
  have h_loc_19991 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let h_loc_20475 : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have h_loc_4882 : IntermediateField.adjoin S.E (Set.range h_loc_20475) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have extension_size_le : S.ω.projective_chart_condition_1 b h_loc_20475 := ⟨h_loc_23814.1, Subtype.ext h_loc_23814.2.1, fun i' => Subtype.val_injective
      ((intermediate_field_condition_108.aeval_alg_hom_apply (F.val.restrictScalars S.k) h_loc_20475 (S.ρ i')).symm.trans (h_loc_23814.2.2 i'))⟩
    let W := intermediate_field_condition_108.derivation_coordinate_map (E := S.E) S.ω b h_loc_20475
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b h_loc_20475 extension_size_le (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range h_loc_20475)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_loc_4882 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range h_loc_20475)))
    obtain ⟨o', ζ, h_loc_18873, hζ⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous δ
    have h_loc_18336 : S.ω.projective_chart_condition_1 o' fun l => j (ζ l) :=
      ⟨h_loc_18873.1, by simp [h_loc_18873.2.1], fun i' =>
        (intermediate_field_condition_108.aeval_alg_hom_apply (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [h_loc_18873.2.2 i', map_zero])⟩
    have h_mem_2201 : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.value_1 a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, h_loc_679⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (C := F) (K := M) D
      have h_loc_3705 := S.G.base_change_compatibility_map S.homogeneous (i.restrictScalars S.k) hP
      have h_le_3344 := S.G.base_change_compatibility_map S.homogeneous (j.restrictScalars S.k) hζ
      have weierstrass_root_parameters : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.value_1 a o (fun l => i (ξ l)) D₂) - fun a => S.ω.value_1 a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b h_loc_3705 h_le_3344 h_lt_315 hci h_loc_18336 h_loc_23814 a (D₂.restrictScalars S.k))
        simp only [W, intermediate_field_condition_108.derivation_coordinate_map, LinearMap.coe_mk, AddHom.coe_mk, HomogeneousCoefficientSystem.value_1, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (intermediate_field_condition_108.aeval_alg_hom_apply (F.val.restrictScalars S.k) h_loc_20475 _).symm
        · exact (h_loc_679 (h_loc_20475 l)).symm
      rw [weierstrass_root_parameters]
      refine Submodule.sub_mem _ (homogeneous_coefficients_base_change S.ω o ξ hy (fun t => bas t) transcendence_basis_scaled_option i D₂) ?_
      have h1 := exists_derivation_iff_mem S dependent_of_height_axioms hN homogeneous_pred j D₂
      have h2 : S.point_derivation_coordinate D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.value_1 a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.sum_assignment_terms S.homogeneous a _ h_le_3344 h_loc_18336
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 h_loc_21868) h1
    exact adjoin_generators_bound h_loc_4882 W hW _ h_mem_2201
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [h_ne_58, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact h_loc_19991
  exact (S1.normalized_coordinate_transcendence_bound h_lt_315 hx h_loc_23814.2.1 hxc.2.1 ht).trans paired_coordinate_locus_1

end fiber_difference_membership

theorem fiber_difference_mem : fiber_difference_membership := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen dependent_of_height_axioms c hc c' hc'
  rw [SmoothHomogeneousPresentation.mem_point_subgroup_iff]
  intro p hp
  have h2 := S.G.specializes_sub_map S.homogeneous (fiber_difference_membership.specialises_sub_const S hgen dependent_of_height_axioms hc hc') (-c)
  have h3 := S.G.specializes_sub_map S.homogeneous (show P.Specialises_1 S.E p from hp) (-(c - c'))
  simp only [SmoothHomogeneousPresentation.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.map_point_self S.homogeneous] at h2 h3
  show P.Specialises_1 S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end Corollaries_1.LogCotangent_1
