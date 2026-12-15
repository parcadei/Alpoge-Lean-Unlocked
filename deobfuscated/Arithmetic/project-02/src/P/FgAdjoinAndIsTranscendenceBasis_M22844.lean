import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_base_change_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def fg_adjoin_and_is_transcendence_basis (S : FiniteFieldFamily L) (I : Set S.ι) (hI : I.Nonempty) : FiniteFieldFamily L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  has_100 i := S.has_100 i.1
  X i := S.X i.1
  adj_100 := id
  pos := hI.to_subtype
  pointwise_refl_eq_1 _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def reindexed_term_comparison {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (I : Set S.ι) (hI : I.Nonempty) : ResidueValuationFamily F (fg_adjoin_and_is_transcendence_basis S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem compatible_reductions_reindex {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    (h : CompatibleValuationReductions b M.toResidueValuationFamily) (I : Set S.ι) (hI : I.Nonempty) : CompatibleValuationReductions b (reindexed_term_comparison M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  residue_reduction_add i := h.residue_reduction_add i.1
  reduce_prime_pow_mul i := h.reduce_prime_pow_mul i.1
  map_algebra_map_eq_algebra_map_residue i := h.map_algebra_map_eq_algebra_map_residue i.1
  ad_mul_vec_eq_zero_map i := h.ad_mul_vec_eq_zero_map i.1
  exists_at_valuation i := h.exists_at_valuation i.1
  frame i := h.frame i.1

def exists_map_of_aeval_eq_zero_iff {S : FiniteFieldFamily L} (I : Set S.ι) (hI : I.Nonempty) (σ : (fg_adjoin_and_is_transcendence_basis S I hI).monodromy_comparison_condition) : S.monodromy_comparison_condition := ⟨σ.1.1, σ.2⟩

theorem initial_term_embedding_injective {S : FiniteFieldFamily L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (exists_map_of_aeval_eq_zero_iff I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [exists_map_of_aeval_eq_zero_iff] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem pole_degree_eq_sum {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : Bou_101)
    {g : K} (hg : g ≠ 0) :
    (hol_100 k g).divisor_degree_1 = ∑ x ∈ (hC.algebraic_relation k K g hg).toFinset, max 0 (-x.valuation_pow_degree_le_of_total_degree_le g) := by
  unfold CartierDivisor.divisor_degree_1 Finsupp.sum
  have hs : (hol_100 k g).support = (hC.algebraic_relation k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [holomorphic_order_eq_valuation_exponent hC.algebraic_relation hg]

theorem sum_injective_indicator_le {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (wed_100 : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 wed_100
      _ = v := one_mul v
  · simp [hp]

theorem integral_presentation_inv_sub_iff {b : Valuation Ω ℝ≥0} (hb : AlgebraicallyClosedValuedExtension L b) (hG : TranscendentalPlaceData.valuation_subring_condition_8)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : IntegralValuationPresentation b w ((u - algebraic_relation_of_cofinite_specializations Ω l)⁻¹) ↔ IntegralValuationPresentation b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.pol_103 l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.pol_103 l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [algebraic_relation_of_cofinite_specializations] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [algebraic_relation_of_cofinite_specializations, sub_eq_add_neg]

end valuation_base_change_holds

namespace valuation_base_change_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem valuation_section_criterion (k : NormalLevelSubgroup) (hR : ValuationRingParametrization) [IsCurveFunctionField Ω F] {t : Ω} (ht : TrivialPolynomialReduction L t) (X : Frame Ω F)
    (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) {u : F}
    (hu : ∀ w, IntegralValuationPresentation b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.monodromy_comparison_condition) : u ∈ M.Pol_101 β ∨ u⁻¹ ∈ M.Pol_101 β := by
  have hC : Bou_101 := k.has_100
  have hb : AlgebraicallyClosedValuedExtension L b.1 := k.alg_closed_extension_of_trivial_reduction ht b
  have hV : CompatibleValuationReductions b.1 M.toResidueValuationFamily := hM.toCompatibleValuationReductions
  have hMod : IntegralProjectiveFamily X b.1 M := k.relation_height_data ht X hM
  have hK := k.normal_level_of_local_section ht hM
  let I : Set S.ι := {i | IntegralValuationPresentation b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, wed_100⟩ := k.place_index_condition L Ω F b.1 hb u (TranscendentalPlaceData.transcendental_of_ne_constants hc)
      (hC.divisor_degree_1 Ω F u hc).1
    have h0 := (wed_100 (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show IntegralValuationPresentation b.1 (M.v i) u by rw [hi]; exact h0⟩
  let exists_monic_annihilator_of_commute : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - algebraic_relation_of_cofinite_specializations Ω l') < 1 then h.choose else 0
  let reduction_of_canonical_height_hypotheses : Finset L := (insert β (insert (S.adj_100 β) S.filtration_data_of_injective_cast)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image exists_monic_annihilator_of_commute
  have := hb.infinite_of_trivial_reduction
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset reduction_of_canonical_height_hypotheses
  have hul : u - algebraic_relation_of_cofinite_specializations Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have level_ne_one : ∀ i, M.v i (algebraic_relation_of_cofinite_specializations Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.pol_103 l
  have h_loc_2787 : ∀ i ∈ I, M.v i (u - algebraic_relation_of_cofinite_specializations Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.pol_103 l)
  have hvf : ∀ i, M.v i (u - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [h_loc_2787 i hi]
    · have hn := (k.place_valuation_condition_2 L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - algebraic_relation_of_cofinite_specializations Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - algebraic_relation_of_cofinite_specializations Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ exists_monic_annihilator_of_commute i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - algebraic_relation_of_cofinite_specializations Ω (exists_monic_annihilator_of_commute i)) < 1 := by
          simp only [exists_monic_annihilator_of_commute, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - algebraic_relation_of_cofinite_specializations Ω l = (u - algebraic_relation_of_cofinite_specializations Ω (exists_monic_annihilator_of_commute i)) + algebraic_relation_of_cofinite_specializations Ω (exists_monic_annihilator_of_commute i - l) := by
          simp only [algebraic_relation_of_cofinite_specializations, map_sub]
          ring
        have e2 : M.v i (algebraic_relation_of_cofinite_specializations Ω (exists_monic_annihilator_of_commute i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (algebraic_relation_of_cofinite_specializations Ω l) < M.v i u := lt_of_le_of_lt (level_ne_one i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ with h_arg_5757
  have eq_zero_of_rat_mul_integral : f ≠ 0 := inv_ne_zero hul
  have h_mem_2346 : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [h_arg_5757, map_inv₀, h_loc_2787 i hi, inv_one]
  have h_loc_23654 : ∀ i ∈ I, ∀ P : Place_1 L (S.K i), P.valuation_pow_degree_le_of_total_degree_le (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (IntegralValuationPresentation.valuation_eq_one_of_presentation (show IntegralValuationPresentation b.1 (M.v i) u from hi))
    have hrs : M.red i (u - algebraic_relation_of_cofinite_specializations Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.red_sub hu1 (level_ne_one i), hV.map_algebra_map_eq_algebra_map_residue]
    have eva_108 : M.red i (u - algebraic_relation_of_cofinite_specializations Ω l) ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero (le_of_eq (h_loc_2787 i hi))).1 (h_loc_2787 i hi)
    rw [h_arg_5757, hV.red_inv_of_valuation_one (h_loc_2787 i hi), P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 eva_108, hrs] at hP
    rw [hrs] at eva_108
    have has_independent_restrictions : P.finrank_le_sum_local_contributions 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 has_independent_restrictions
  have hlo_168 : ∀ i ∈ I, ∀ P : Place_1 L (S.K i), P.valuation_pow_degree_le_of_total_degree_le (M.red i f) < 0 →
      (⟨i, P⟩ : S.monodromy_comparison_condition) ∉ S.filtration_data_of_injective_cast ∧ (⟨i, P⟩ : S.monodromy_comparison_condition) ≠ β ∧ (⟨i, P⟩ : S.monodromy_comparison_condition) ≠ S.adj_100 β := by
    intro i hi P hP
    have e := h_loc_23654 i hi P hP
    have combine_arithmetic_bounds : ∀ γ ∈ insert β (insert (S.adj_100 β) S.filtration_data_of_injective_cast), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => combine_arithmetic_bounds _ (by simp [h]) e, fun h => combine_arithmetic_bounds _ (by simp [h]) e,
      fun h => combine_arithmetic_bounds _ (by simp [h]) e⟩
  let Z := (hC.algebraic_relation Ω F f eq_zero_of_rat_mul_integral).toFinset
  have h_loc_20465 : ∀ i ∈ I, ∀ P : Place_1 L (S.K i), P.valuation_pow_degree_le_of_total_degree_le (M.red i f) < 0 →
      P.valuation_pow_degree_le_of_total_degree_le (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.valuation_pow_degree_le_of_total_degree_le f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := hlo_168 i hi P hP
    have h1 := k.finsum_over_fiber_eq_base_add_ite ht hM ⟨i, P⟩ eq_zero_of_rat_mul_integral
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.eq_dehomogenization_of_homogeneous_iff ⟨i, P⟩ f 1 (by rw [one_smul]; exact h_mem_2346 i hi)
    rw [one_smul] at h2
    have h_loc_8599 : S.adj_100 ⟨i, P⟩ = ⟨i, P⟩ := S.not_mem_iff_fixed.1 hn
    have h3 : M.lie_102 ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.valuation_pow_degree_le_of_total_degree_le f else 0 :=
      M.sum_over_fiber hC _ eq_zero_of_rat_mul_integral
    have h4 : P.valuation_pow_degree_le_of_total_degree_le (M.red i f) = M.lie_102 ⟨i, P⟩ f := by
      unfold AnalyticLocalSection.lie_102
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [AnalyticLocalSection.Over, h_loc_8599, or_self]
  have hbound : ∀ i ∈ I, ∀ P : Place_1 L (S.K i), max 0 (-P.valuation_pow_degree_le_of_total_degree_le (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.valuation_pow_degree_le_of_total_degree_le f) else 0 := by
    intro i hi P
    by_cases hP : P.valuation_pow_degree_le_of_total_degree_le (M.red i f) < 0
    · rw [max_eq_right (by omega), h_loc_20465 i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := hlo_168 i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have h_loc_15517 : is_valid_search_procedure b.1 (reindexed_term_comparison M I hI).v f := by
    intro w
    rw [integral_presentation_inv_sub_iff hb k.place_valuation_condition_2 w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show IntegralValuationPresentation b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have exists_weighted_homogeneous_monic_relation := k.place_extension_condition_13 L Ω F b.1 (fg_adjoin_and_is_transcendence_basis S I hI) (reindexed_term_comparison M I hI) hb (compatible_reductions_reindex hV I hI) f h_loc_15517
  have h_loc_23864 : ∀ i : (fg_adjoin_and_is_transcendence_basis S I hI).ι, (reindexed_term_comparison M I hI).red i f ≠ 0 := fun i =>
    (hV.valuation_eq_one_iff_red_ne_zero (le_of_eq (h_mem_2346 i.1 i.2))).1 (h_mem_2346 i.1 i.2)
  let T := (Finset.univ : Finset (fg_adjoin_and_is_transcendence_basis S I hI).ι).sigma fun i =>
    (hC.algebraic_relation L ((fg_adjoin_and_is_transcendence_basis S I hI).K i) ((reindexed_term_comparison M I hI).red i f) (h_loc_23864 i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.valuation_pow_degree_le_of_total_degree_le f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.valuation_pow_degree_le_of_total_degree_le f) else 0 := by
    rw [← pole_degree_eq_sum hC eq_zero_of_rat_mul_integral, exists_weighted_homogeneous_monic_relation]
    calc ∑ i : (fg_adjoin_and_is_transcendence_basis S I hI).ι, (hol_100 L ((reindexed_term_comparison M I hI).red i f)).divisor_degree_1
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = exists_map_of_aeval_eq_zero_iff I hI σ ∧ ¬M.Over x β then max 0 (-x.valuation_pow_degree_le_of_total_degree_le f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [pole_degree_eq_sum hC (h_loc_23864 i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = exists_map_of_aeval_eq_zero_iff I hI σ ∧ ¬M.Over x β then max 0 (-x.valuation_pow_degree_le_of_total_degree_le f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          sum_injective_indicator_le T (exists_map_of_aeval_eq_zero_iff I hI) (initial_term_embedding_injective I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.valuation_pow_degree_le_of_total_degree_le f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.valuation_pow_degree_le_of_total_degree_le f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.valuation_pow_degree_le_of_total_degree_le f) else 0)
        + if ¬M.Over y β then max 0 (-y.valuation_pow_degree_le_of_total_degree_le f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.valuation_pow_degree_le_of_total_degree_le f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases h_loc_21712 : x ∈ Z
    · have hz := key x h_loc_21712
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.valuation_pow_degree_le_of_total_degree_le f = 0 := by simpa [Z] using h_loc_21712
      exact Or.inr (by omega)
  have h_mem_1140 : f ∈ M.Pol_101 β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, exi_115⟩ := hunit f h_mem_1140
  have nonvanishing_on_closed_ball_of_frequently : algebraic_relation_of_cofinite_specializations Ω l ∈ M.Pol_101 β := M.algebra_map_mem_of_valuation_le_one hC hV β (hb.pol_103 l)
  by_cases h0 : M.ev β f = 0
  · right
    have h_mem_5 : 1 + algebraic_relation_of_cofinite_specializations Ω l * f ∈ M.Pol_101 β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem nonvanishing_on_closed_ball_of_frequently h_mem_1140)
    obtain ⟨-, -, -, h_loc_15145⟩ := hunit _ h_mem_5
    have h_lt_42 : M.ev β (1 + algebraic_relation_of_cofinite_specializations Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + algebraic_relation_of_cofinite_specializations Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.residue_reduction_add _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (level_ne_one _) (hvf _)),
          hV.reduce_prime_pow_mul _ _ _ (level_ne_one _) (hvf _), hV.map_algebra_map_eq_algebra_map_residue, hV.pow_succ_le_sup]
      have has_independent_restrictions := (hMod.value β f h_mem_1140).1
      have h1r : β.2.finrank_le_sum_local_contributions 1 (M.red β.1 f) := (β.2.place_val_eq_zero_iff hC has_independent_restrictions).1 h0
      have h2 : β.2.finrank_le_sum_local_contributions 1 (M.red β.1 (1 + algebraic_relation_of_cofinite_specializations Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.constant_regular_at_place hC.field_algebra_condition l) h1r
      exact β.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h2
    have hinv := (h_loc_15145.1 (by rw [h_lt_42]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + algebraic_relation_of_cofinite_specializations Ω l * f)⁻¹ := by
      have h1 : (u - algebraic_relation_of_cofinite_specializations Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + algebraic_relation_of_cofinite_specializations Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ eq_zero_of_rat_mul_integral, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem h_mem_1140 hinv
  · left
    have hinv := (exi_115.1 h0).2
    rw [h_arg_5757, inv_inv] at hinv
    have e : u = (u - algebraic_relation_of_cofinite_specializations Ω l) + algebraic_relation_of_cofinite_specializations Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv nonvanishing_on_closed_ball_of_frequently

end valuation_base_change_holds

theorem valuation_base_change_holds : valuation_base_change_condition_5 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : Bou_101 := k.has_100
  have hV : CompatibleValuationReductions b.1 M.toResidueValuationFamily := hM.toCompatibleValuationReductions
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.algebra_map_mem_of_valuation_le_one hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.algebra_map_mem_of_valuation_le_one hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact valuation_base_change_holds.valuation_section_criterion k hR ht X b hM hu hc β

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
