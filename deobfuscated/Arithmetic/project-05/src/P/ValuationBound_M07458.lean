module
public import P.HomogeneousEvalOfCompatiblePoints_M21337
public import P.ExistsDisjointReindexing_M26066
public import P.ExistsPolynomialOnPrincipalOpen_M87878
public import P.ExistsLinearEquationsForSpan_M24892

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

open intermediate_number_field_condition_3 intermediate_field_criterion_3 nonarchimedean_condition valuation_radius_bound_one_criterion in
theorem valuation_bound_7 : valuation_radius_bound_one_criterion := by
  intro hCK h_le_1328 hSI h_loc_9999 _ S K _ _ _ _ P hP S₀ h_loc_5334 height_ratio_le F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, h_loc_17812, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have h_loc_21805 : ∀ (D : Derivation S.E K K) a, S.point_derivation_coordinate D P a = S.ω.value_1 a o ξ D := fun D a =>
    S.G.sum_assignment_terms S.homogeneous a (D.restrictScalars S.k) h_loc_17812 h
  obtain ⟨⟨m, e, he⟩, C, hN, h_le_3171⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have lie_bracket_eq_zero_of_ne : ∀ t, (∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := S.E) S.ω o ξ) D ∧ derivation_coordinates_1 S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam homogeneous_pred D
  have h_loc_24662 : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, h_loc_8654⟩ := (lie_bracket_eq_zero_of_ne _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact homogeneous_pred (e j) ⟨D₀, funext fun a => (h_loc_21805 D₀ a).trans (congrFun h_loc_8654 a)⟩
  have hlo_136 : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (h_loc_24662 j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := S.E) S.ω o ξ) D by
    have h1 := hlo_136 _ ((lie_bracket_eq_zero_of_ne _).1 ⟨D, hst, rfl⟩)
    simpa only [derivation_coordinates_apply, h_loc_21805] using h1
  by_contra h_arg_9255
  have szp_100 : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra szp_100
    push_neg at szp_100
    refine h_arg_9255 ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := exists_scalar_preimage (C := C)
      (IntegralExtensions_2.is_algebraic_of_derivations_zero (K := C) (x := ⟨f, hf⟩) fun D' => by rw [szp_100 D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := szp_100
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, h_le_3171 f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← wed_100]
    exact hf v
  obtain ⟨valuation_eq_uniformizer_pow_2, h_arg_6627, h_le_1116⟩ := exists_linear_equations_for_span e
  have h_lt_1248 : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, h_arg_6627 i a • t a = 0) →
      ∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := S.E) S.ω o ξ) D ∧ derivation_coordinates_1 S.ω o ξ D = t :=
    fun t ht => (lie_bracket_eq_zero_of_ne t).2 ((h_le_1116 K t).1 ht)
  have h_loc_15940 : ∀ (v : Derivation C K K) i, ∑ a, h_arg_6627 i a • S.ω.value_1 a o ξ v = 0 := by
    intro v i
    have h_le_8635 : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (h_le_1116 K _).2 ((lie_bracket_eq_zero_of_ne _).1 ⟨_, h_le_8635, rfl⟩) i
  have h_loc_1113 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, h_arg_6627 i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (h_le_1116 S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have exi_115 : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.value_1 a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, h_loc_18705⟩ := (lie_bracket_eq_zero_of_ne _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext wed_100]
    exact (derivation_coordinates_apply S.ω o ξ D a).symm.trans (congrFun h_loc_18705 a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := h_le_1328 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m valuation_eq_uniformizer_pow_2 e h_arg_6627 h_loc_1113 h_loc_15940 exi_115
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin valuation_eq_uniformizer_pow_2 → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, h_arg_6627 i a • S.ω.value_1 a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, h_arg_6627 i a • S.ω.value_1 a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have form_nonneg_of_mem : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, h_arg_6627 i a • S.ω.value_1 a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ form_nonneg_of_mem]
  have h_loc_12968 : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, h_arg_6627 i a • S.ω.value_1 a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S hP
    exact ⟨(τ (.ofAdd ⟨s, h_loc_5334 hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      fixed_of_translation_on_constants S hP h_loc_5334 height_ratio_le h h_loc_17812 C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', h_arg_10262, h_loc_892⟩ :=
    normalized_coordinate_field_condition S h_loc_17812 h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (mem_and_valuation_lt_one_of_specialization ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, h_loc_22856⟩ := h_loc_9999 S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N valuation_eq_uniformizer_pow_2 n o' (fun i => y i.1 i.2) h_arg_6627 w
    (fun j => ⟨(hy j).1, (hy j).2.1, h_loc_12968 j⟩) ⟨D', hD'⟩
    (fun _ h0 => derivation_eq_zero_of_vanish (w' := w) hN' h_lt_1248 one_pos hrel S.spanning h hξ h0)
    (fun _ hs => derivation_eq_zero_of_coordinates (w' := w) hN' h_lt_1248 one_pos hrel S.spanning S.closed h hξ hs) F' h_arg_10262
    (T ∪ T₂)
  have h_loc_25116 : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (mem_and_valuation_lt_one_of_specialization ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := h_loc_892 (rename (fun i => (some i.1, i.2)) q) (by
    rw [h_loc_25116]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, h_mem_2162, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.BaseChangeCompatibility x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (nonzero_scale_reduction.aeval_eq_zero_of_chart_vanishing S hA.2 h_loc_17812 h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have h_mem_1106 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing h_loc_17812 hpx h.2.1 hxo).1 (hA.1 h_mem_2162) q' hq'
    exact h1
  obtain ⟨x', h_arg_3895, h_loc_22620, h_arg_1702, h_arg_8578, h_loc_21336⟩ := hx₀ p x hpx hxo h_mem_1106
    (fun σ hσ => by simpa only [one_smul] using (hx p h_mem_2162).1 σ hσ) hxq
  obtain ⟨O, h_loc_22810, hnot⟩ := h_loc_22856 (fun i => x' (some i.1, i.2)) (fun i => h_loc_22620 _ _)
    (fun q₁ hq₁ => by
      have h1 := h_arg_1702 (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_loc_25116, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at h_loc_21336
      exact h_loc_21336)
  have hint : IntegralAt_1 S.ω.Λ O x := (S.is_integral_iff_polynomial_expansion O hpx).1 (by
    simpa only [one_smul] using (hx p h_mem_2162).2 O fun t ht => h_loc_22810 t (Finset.mem_union_left _ ht))
  have hint' : IntegralAt_1 S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext h_arg_3895
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' h_arg_1702 h_arg_8578 O (fun t ht => h_loc_22810 t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end Corollaries_1.LogCotangent_1
