module
public import P.GoodReduction_M89174
public import P.DedekindIdealConditionHolds_M78151
public import P.IsIntegralOfMemSubalgebra_M11298
public import P.MonicSpecializationBound_M31054
public import P.RightEqOneOfMulEqOne_M46523
public import P.FiniteValuationNeOne_M32321

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

theorem evaluation_coordinate_eq_one (hρ : ρ (X (standard_derivation_conditions hM)) ≠ 0) :
    evaluation_coordinate hM ρ (standard_derivation_conditions hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem adjoin_evaluation_coordinates_eq_top_2 : IntermediateField.adjoin L (Set.range (evaluation_coordinate hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (evaluation_field hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem evaluation_coordinate_linear_relation {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (evaluation_field hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (evaluation_field hM ρ) K').comp (algebraMap L (evaluation_field hM ρ)))
    (a : Der_100 g M → L) :
    specialized_rank_value hM ρ (fun c => j (a c)) = algebraMap (evaluation_field hM ρ) K'
      (∑ c, algebraMap L (evaluation_field hM ρ) (a c) * evaluation_coordinate hM ρ c) := by
  simp only [specialized_rank_value, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem specialized_rank_base_change (a : Der_100 g M → L) :
    specialized_rank_value hM ρ (L' := L) (K' := evaluation_field hM ρ) a =
      ∑ c, algebraMap L (evaluation_field hM ρ) (a c) * evaluation_coordinate hM ρ c := by
  simp [specialized_rank_value]

theorem evaluation_coordinate_normalization (hρ : ρ (X (standard_derivation_conditions hM)) ≠ 0) :
    ∑ c, algebraMap L (evaluation_field hM ρ)
      (if c = standard_derivation_conditions hM then 1 else 0) * evaluation_coordinate hM ρ c = 1 := by
  simp [apply_ite, ite_mul, evaluation_coordinate_eq_one hρ]

theorem directional_valuation_bound_of_top (hA : dominating_transcendence_basis) (hP : exists_monic_relation_with_bezout_identity) (hU : ideal_class_bound_1)
    (hG : GoodReduction_1) : arithmetic_dedekind_extension_condition := by
  intro h_loc_5469 _ h_arg_2738 _ g M hM L _ _ F _ _ ρ δ hρ exists_weighted_homogeneous_monic_relation halg trace_bound_of_entry_bounds
  obtain ⟨bound_mono_left, hind, hint⟩ := hA L (evaluation_field hM ρ) g _ (evaluation_coordinate hM ρ)
    adjoin_evaluation_coordinates_eq_top_2 trace_bound_of_entry_bounds
  obtain ⟨u, hu⟩ : ∃ u : Fin g → evaluation_field hM ρ,
      u = fun j => ∑ c, algebraMap L _ (bound_mono_left j c) * evaluation_coordinate hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → Der_100 g M → L :=
    Fin.cons (fun c => if c = standard_derivation_conditions hM then 1 else 0) bound_mono_left
  have h_loc_20204 : ∑ c, algebraMap L (evaluation_field hM ρ) (a' 0 c) * evaluation_coordinate hM ρ c = 1 :=
    evaluation_coordinate_normalization hρ
  have h_loc_3026 : ∀ i, ∑ c, algebraMap L (evaluation_field hM ρ) (a' i.succ c) *
      evaluation_coordinate hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => specialized_rank_value hM ρ (L' := L) (K' := evaluation_field hM ρ)
      (a' i.succ) / specialized_rank_value hM ρ (a' 0)) = u := by
    funext i
    rw [specialized_rank_base_change, specialized_rank_base_change, h_loc_20204, div_one, h_loc_3026]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (evaluation_field hM ρ) := by
    have h := (exists_weighted_homogeneous_monic_relation L (evaluation_field hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have denominator_mul_height_le_prod : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := trace_bound_of_entry_bounds
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, h_monic_17, scaled_root_bound, h_loc_9115, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (evaluation_field hM ρ) g u θ f A B D (Der_100 g M)
    (Fin g × Der_100 g M) (evaluation_coordinate hM ρ) (fun p => bound_mono_left p.1 p.2) denominator_mul_height_le_prod halg hadj scaled_root_bound hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : IsCompositum_1 b (algebraMap L (evaluation_field hM ρ)) (algebraMap L' K')
      (algebraMap (evaluation_field hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨h_inj_21, h_loc_8137, h_loc_21052, hf, hB', h_le_3096, h_arg_1365, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (evaluation_field hM ρ) K').comp
    (algebraMap L (evaluation_field hM ρ))).toAlgebra
  haveI : IsScalarTower L (evaluation_field hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → Der_100 g M → L' := fun i c => b (a' i c)
  have coefficient_linear_map_3 : ∀ i, specialized_rank_value hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (evaluation_field hM ρ) (a' i c) * evaluation_coordinate hM ρ c) :=
    fun i => evaluation_coordinate_linear_relation b hj (a' i)
  have hT : (fun i : Fin g => specialized_rank_value hM ρ (K' := K') (a'' i.succ) /
      specialized_rank_value hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [coefficient_linear_map_3, coefficient_linear_map_3, h_loc_20204, map_one, div_one, h_loc_3026]
    rfl
  have htop := dedekind_ideal_condition_13.adjoin_range_eq_top_of_compositum b hc
  have h_finite_24 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (exists_weighted_homogeneous_monic_relation L' K' a'' htop (by rw [hT]; exact h_inj_21)).1
    rwa [hT] at h
  obtain ⟨O, h_loc_18737, h_mem_1949, hrank⟩ := h_loc_5469 L' K' g (algebraMap _ K' ∘ u) w' h_inj_21
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_loc_16164 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_loc_9115
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨com_102, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O h_loc_8137 (h_monic_17.map _) h_loc_21052 h_loc_16164
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_le_3096 d)
    (by obtain ⟨d, hd⟩ := h_arg_1365; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    h_loc_18737 h_mem_1949 hrank
  obtain ⟨O', h_subset_106, h_loc_84⟩ := h_arg_2738 L' K' g w' O (algebraMap _ K' ∘ u) h_inj_21 h_finite_24 h_loc_18737 com_102 hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = standard_derivation_conditions hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [coefficient_linear_map_3, h_loc_20204, map_one]
    exact one_ne_zero
  · intro c
    rw [coefficient_linear_map_3, h_loc_20204, map_one, div_one, ← SetLike.mem_coe, h_subset_106]
    exact hs O h_loc_18737 c
  · convert h_loc_84 using 1
    rw [← hT]
    funext i
    simp

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound

public theorem dedekind_extension_theorem : arithmetic_dedekind_extension_condition :=
  arithmetic_dedekind_extension_condition.directional_valuation_bound_of_top arithmetic_dedekind_extension_condition.dominating_transcendence_basis_holds arithmetic_dedekind_extension_condition.intermediate_polynomial_property
    arithmetic_dedekind_extension_condition.ideal_class_estimate arithmetic_dedekind_extension_condition.good_reduction_holds

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound
