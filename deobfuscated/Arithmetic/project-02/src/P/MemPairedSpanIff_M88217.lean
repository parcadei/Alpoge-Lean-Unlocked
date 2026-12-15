import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace valuation_extension_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem place_order_zero {k K : Type} [Field k] [Field K] [Algebra k K] (x : Place_1 k K) : x.valuation_pow_degree_le_of_total_degree_le (0 : K) = 0 := by
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold Place_1.valuation_index
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem local_condition_zero_of_mem (x : Place_1 Ω F) {a : F} (ha : a ∈ x.R) : x.finrank_le_sum_local_contributions 0 a := by
  right
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem sign_mem_of_monodromy {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.Pol_101 β := by
  have wed_100 : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : Place_1 Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => local_condition_zero_of_mem x (hR x), wed_100 _, wed_100 _⟩

theorem sum_norm_sq_unit {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem section_parameter_value_eq_one {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b M) (β : S.monodromy_comparison_condition) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.ad_mul_vec_eq_zero_map β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, place_order_zero] at h1
  exact absurd h1 zero_ne_one

theorem adjoint_pair_values {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b M) {β : S.monodromy_comparison_condition}
    (hβ : β ∈ S.filtration_data_of_injective_cast) : M.v β.1 (M.par (S.adj_100 β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, section_parameter_value_eq_one hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem valuation_eq_one_of_close_to_nonzero_scalar (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem valuation_parameter_sum_eq_one {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b M) {β : S.monodromy_comparison_condition}
    (hβ : β ∈ S.filtration_data_of_injective_cast) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.adj_100 β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.adj_100 β)) < M.v β.1 (M.par β) := by
    rw [map_mul, valuation_eq_one_of_close_to_nonzero_scalar _ hω, one_mul, section_parameter_value_eq_one hM β]
    exact adjoint_pair_values hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, section_parameter_value_eq_one hM β]

theorem reduction_add_signed_partner {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b M) {β : S.monodromy_comparison_condition}
    (hβ : β ∈ S.filtration_data_of_injective_cast) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.adj_100 β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.adj_100 β)) < 1 := by
    rw [map_mul, valuation_eq_one_of_close_to_nonzero_scalar _ hω, one_mul]
    exact adjoint_pair_values hM hβ
  rw [hM.residue_reduction_add β.1 _ _ (section_parameter_value_eq_one hM β).le hlt.le, (hM.ad_mul_vec_eq_zero_map β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : FiniteFieldFamily L} (P : Finset S.monodromy_comparison_condition) : Finset S.monodromy_comparison_condition := P ∪ P.image S.adj_100

theorem mem_paired_span_iff {S : FiniteFieldFamily L} (P : Finset S.monodromy_comparison_condition) (β : S.monodromy_comparison_condition) : β ∈ both P ↔ β ∈ P ∨ S.adj_100 β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.adj_100 β, h, S.pointwise_refl_eq_1 β⟩⟩
  rw [← h, S.pointwise_refl_eq_1]
  exact hγ

theorem mem_moved_set_iff {S : FiniteFieldFamily L} (β : S.monodromy_comparison_condition) : β ∈ S.filtration_data_of_injective_cast ↔ S.adj_100 β ≠ β := by
  unfold FiniteFieldFamily.filtration_data_of_injective_cast
  rw [Set.Finite.mem_toFinset]
  rfl

theorem mem_marked_fiber_of_mem_or_adjoint {S : FiniteFieldFamily L} {P : Finset S.monodromy_comparison_condition} (hP : P ⊆ S.filtration_data_of_injective_cast) {β : S.monodromy_comparison_condition} (h : β ∈ P ∨ S.adj_100 β ∈ P) :
    β ∈ S.filtration_data_of_injective_cast := by
  rcases h with h | h
  · exact hP h
  · have h' := (mem_moved_set_iff _).mp (hP h)
    rw [S.pointwise_refl_eq_1] at h'
    exact (mem_moved_set_iff _).mpr fun e => h' e.symm

theorem adjoint_mem_or_iff {S : FiniteFieldFamily L} {P : Finset S.monodromy_comparison_condition} {β : S.monodromy_comparison_condition} :
    (S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P) ↔ (β ∈ P ∨ S.adj_100 β ∈ P) := by
  rw [S.pointwise_refl_eq_1, or_comm]

end valuation_extension_condition

open _root_.w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_extension_condition in
theorem valued_extension_condition_holds : valuation_extension_of_discriminant_error := by
  intro k transcendence_basis_specialization_step L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.normal_level_of_local_section hB hM
  have wed_100 : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact valuation_parameter_sum_eq_one hM (mem_marked_fiber_of_mem_or_adjoint hP h) hω
    · exact map_one _
  have eva_108 : ∀ β, q β ≠ 0 := fun β h0 => by
    have := wed_100 β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have exists_bounded_automorphy_factor_1 : ∀ β, M.height_estimate_of_quartic_duplication Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.adj_100 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_paired_span_iff P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact wed_100 β
      rw [hK.eq_dehomogenization_of_homogeneous_iff β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), reduction_add_signed_partner hM (mem_marked_fiber_of_mem_or_adjoint hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((mem_paired_span_iff P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.even_height_inequalities_zero β 1 one_ne_zero
  have h_loc_1628 : ∀ x : Place_1 Ω F, x.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := fun x => by
    simpa using k.has_100.field_algebra_condition Ω F x 1 one_ne_zero
  refine ⟨⟨eva_108, fun β => ?_, fun i P₁ P₂ => by rw [wed_100 ⟨i, P₁⟩, wed_100 ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.adj_100 β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (adjoint_mem_or_iff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.pointwise_refl_eq_1]
      have tan_101 : M.par β + ω * M.par (S.adj_100 β) ≠ 0 := by
        have := eva_108 β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.adj_100 β) + ω * M.par β = ω * (M.par β + ω * M.par (S.adj_100 β)) := by
        rw [mul_add, ← mul_assoc, sum_norm_sq_unit hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self tan_101, mul_one]
      exact sign_mem_of_monodromy M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (adjoint_mem_or_iff.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact sign_mem_of_monodromy M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : Place_1 Ω F | x.valuation_pow_degree_le_of_total_degree_le (q β) ≠ 0}.Finite := fun β => by
      simpa using ((transcendence_basis_specialization_step.mul L Ω F t hB X b S M hM).1 (q β) (eva_108 β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((mem_paired_span_iff P _).mpr h')), h_loc_1628] at hx
    exact hx rfl
  ·
    set D := coordinate_divisor M q i with hD
    have h_loc_19178 : ∀ P' : Place_1 L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.monodromy_comparison_condition) ∈ both P) := by
      intro P'
      rw [hD]
      unfold coordinate_divisor CartierDivisor.witt_vector_of_family
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, exists_bounded_automorphy_factor_1 ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have exists_weighted_homogeneous_monic_relation : valuation_exponent M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases h_loc_19178 P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold FiniteFieldFamily.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.monodromy_comparison_condition)) ?_ ?_
      · intro P' hP'
        rcases h_loc_19178 P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨mem_marked_fiber_of_mem_or_adjoint hP ((mem_paired_span_iff P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [exists_weighted_homogeneous_monic_relation, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
