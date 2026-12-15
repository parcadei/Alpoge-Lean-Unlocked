import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_subring_local_section_condition

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FiniteFieldFamily L}
  (X : Frame Ω F) (M : AnalyticLocalSection Ω F S)

def comparison_scalar (β : S.monodromy_comparison_condition) : F := M.gen X β / (M.par β * (M.par β - M.par (S.adj_100 β)))

def place_interpolant (D : Finset (Place_1 Ω F)) (cs : Place_1 Ω F → Ω) (β : S.monodromy_comparison_condition) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def place_interpolation_coeff {ρ : ℕ} (P : Finset S.monodromy_comparison_condition) (io : S.monodromy_comparison_condition → Fin ρ) (D : Finset (Place_1 Ω F))
    (cs : Fin ρ → Place_1 Ω F → Ω) (β : S.monodromy_comparison_condition) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β then comparison_scalar X M β else 0) + place_interpolant X M D (cs j) β

theorem vanishes_on_marked_fiber {D : Finset (Place_1 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.filtration_data_of_injective_cast) (cs : Place_1 Ω F → Ω)
    {β : S.monodromy_comparison_condition} (hβ : β ∈ S.filtration_data_of_injective_cast) : place_interpolant X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem principal_part_sum_formula {D : Finset (Place_1 Ω F)} (hinj : Set.InjOn M.sp D) (cs : Place_1 Ω F → Ω)
    {y : Place_1 Ω F} (hy : y ∈ D) : place_interpolant X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold place_interpolant
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' eva_108
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) eva_108

theorem comparison_scalar_adjoint {β : S.monodromy_comparison_condition} (hg : M.gen X (S.adj_100 β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.adj_100 β) ≠ 0) (hxy : M.par β - M.par (S.adj_100 β) ≠ 0) :
    comparison_scalar X M (S.adj_100 β) = comparison_scalar X M β + M.gen X β / (M.par β * M.par (S.adj_100 β)) := by
  unfold comparison_scalar
  rw [S.pointwise_refl_eq_1, hg]
  have hyx : M.par (S.adj_100 β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem marked_fiber_comparison {ρ : ℕ} {P : Finset S.monodromy_comparison_condition} (hsub : P ⊆ S.filtration_data_of_injective_cast) {io : S.monodromy_comparison_condition → Fin ρ}
    (h_loc_3846 : ∀ β, io (S.adj_100 β) = io β) {D : Finset (Place_1 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.filtration_data_of_injective_cast)
    (cs : Fin ρ → Place_1 Ω F → Ω)
    (hn : ∀ β ∈ S.filtration_data_of_injective_cast, M.gen X (S.adj_100 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.adj_100 β) ≠ 0 ∧
      M.par β - M.par (S.adj_100 β) ≠ 0) (β : S.monodromy_comparison_condition) (j : Fin ρ) :
    place_interpolation_coeff X M P io D cs (S.adj_100 β) j = place_interpolation_coeff X M P io D cs β j +
      if (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.adj_100 β)) else 0 := by
  by_cases hβ : β ∈ S.filtration_data_of_injective_cast
  · have hβ' : S.adj_100 β ∈ S.filtration_data_of_injective_cast := S.adjoint_mem_iff.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P) ∧ j = io (S.adj_100 β)) ↔
        ((β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β) := by
      rw [S.pointwise_refl_eq_1, h_loc_3846, or_comm]
    unfold place_interpolation_coeff
    rw [vanishes_on_marked_fiber X M hD _ hβ, vanishes_on_marked_fiber X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, comparison_scalar_adjoint X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.adj_100 β = β := S.not_mem_iff_fixed.1 hβ
    have h : ¬((β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem generator_ne_zero_1 {β : S.monodromy_comparison_condition} (h : M.complex_differentiable_iff_antilinear_zero X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure WittCoordinateRelations (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AnalyticLocalSection Ω F S) : Prop where
  exists_finite_bihomogeneous_relations : ∀ β x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.gen X β) = X.K x
  exists_transcendence_basis_of_valuations : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.filtration_data_of_injective_cast, M.gen X (S.adj_100 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.adj_100 β) ≠ 0 ∧
    M.par β - M.par (S.adj_100 β) ≠ 0
  parameter_mem_atlas : ∀ β, M.par β ∈ M.Pol_101 β
  valuation_parameter_eq_one : ∀ β, M.v β.1 (M.par β) = 1
  marked_fiber_parameter_lt_one : ∀ β ∈ S.filtration_data_of_injective_cast, M.v β.1 (M.par (S.adj_100 β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem configuration_map_normalization [Algebra L Ω] [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) {t : Ω} (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t)
    (M : AnalyticLocalSection Ω F S) (hM : IntegralProjectiveFamily X b.1 M) : WittCoordinateRelations X b.1 M := by
  have hpre := hM.pre
  have h_loc_11153 := k.loc.exists_finite_bihomogeneous_relations L Ω F t hB X b S M hpre
  have h_loc_22577 := k.loc.coord L Ω F t hB X b S M hpre
  have ind_103 : ∀ β ∈ S.filtration_data_of_injective_cast, M.par β * M.par (S.adj_100 β) ≠ 0 ∧ M.v β.1 (M.par (S.adj_100 β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.adj_100 β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(h_loc_22577 β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (h_loc_11153 β).1 x hx, fun β => generator_ne_zero_1 X M (h_loc_11153 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((h_loc_22577 β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (h_loc_22577 β).2.2.1,
    fun β hβ => (ind_103 β hβ).2, fun β x hx => ((h_loc_22577 β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (h_loc_22577 β).2.1 _ ((h_loc_22577 β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := ind_103 β hβ
    refine ⟨(k.loc.finite_valuation_condition_8 L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (h_loc_22577 β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [IsCurveFunctionField Ω F]

theorem monodromy_interpolation_congr (hC : Bou_101) {b : Valuation Ω ℝ≥0} (hF : WittCoordinateRelations X b M) {ρ : ℕ} {P : Finset S.monodromy_comparison_condition} (hsub : P ⊆ S.filtration_data_of_injective_cast)
    {io : S.monodromy_comparison_condition → Fin ρ} {D : Finset (Place_1 Ω F)} (cs : Fin ρ → Place_1 Ω F → Ω) {Y Y' : S.monodromy_comparison_condition → Place_1 Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.valuation_pow_degree_le_of_total_degree_le (M.par β - M.par (S.adj_100 β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : Place_1 Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.finrank_le_sum_local_contributions (X.K x) (place_interpolation_coeff X M P io D cs (M.sp x) j) := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  refine hC.to_add_valuation_1 Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.filtration_data_of_injective_cast := h.1.elim (fun h => hsub h) fun h => S.adjoint_mem_iff.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.valuation_pow_degree_le_of_total_degree_le (M.par (M.sp x) - M.par (S.adj_100 (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.over_specialization x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.adj_100 (M.sp x)) =
              -(M.par (S.adj_100 (M.sp x)) - M.par (S.adj_100 (S.adj_100 (M.sp x)))) := by
            rw [S.pointwise_refl_eq_1]
            ring
          rw [e, x.valuation_neg hM, hY _ h1 x (M.over_transform_iff.2 (M.over_specialization x)),
            ite_eq_right (by simpa using hx _ h1)]
      have eva_108 : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.adj_100 (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [comparison_scalar, x.filtration_iff_le_valuation (div_ne_zero (hF.exists_transcendence_basis_of_valuations _) eva_108), x.ord_div hM (hF.exists_transcendence_basis_of_valuations _) eva_108,
        hM Ω F x _ _ hpx hxy, hF.exists_finite_bihomogeneous_relations _ x (M.over_specialization x), hF.clear _ hβ x (M.over_specialization x), hd]
      simp
    · exact x.local_contribution_bound_zero _
  · refine x.local_bound_sum hC.to_add_valuation_1 _ _ _ fun y hy => ?_
    obtain ⟨h_mem_1263, commuting_matrix_polynomial_relation⟩ := Finset.mem_filter.1 hy
    have h_loc_8341 : M.Over y (M.sp x) := by
      rw [← commuting_matrix_polynomial_relation]
      exact M.over_specialization y
    have eva_108 : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.over_specialization x) h_loc_8341 (sub_eq_zero.1 e)]
      exact h_mem_1263)
    have specialize_integer_variables : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.field_algebra_condition Ω F x _ eva_108
    have hz : x.valuation_pow_degree_le_of_total_degree_le (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [specialize_integer_variables, x.order_add_of_order_lt_1 hC ((map_ne_zero _).2 eva_108) (by rw [hc0, hF.coord _ x (M.over_specialization x)]; norm_num),
        hc0]
    by_cases h_loc_8439 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [h_loc_8439, div_zero, mul_zero]
      exact x.local_contribution_bound_zero _
    have h2 : x.finrank_le_sum_local_contributions (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.filtration_iff_le_valuation (div_ne_zero (hF.exists_transcendence_basis_of_valuations _) h_loc_8439), x.ord_div hM (hF.exists_transcendence_basis_of_valuations _) h_loc_8439, hF.exists_finite_bihomogeneous_relations _ x (M.over_specialization x),
        hz, sub_zero]
    simpa using x.place_bound_const_mul hM (x.constant_regular_at_place hC.field_algebra_condition (cs j y)) h2

theorem interpolation_of_injective_specialization (hC : Bou_101) {b : Valuation Ω ℝ≥0} (hF : WittCoordinateRelations X b M) {ρ : ℕ} {P : Finset S.monodromy_comparison_condition} (hsub : P ⊆ S.filtration_data_of_injective_cast)
    {io : S.monodromy_comparison_condition → Fin ρ} {D : Finset (Place_1 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.filtration_data_of_injective_cast) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → Place_1 Ω F → Ω) {y : Place_1 Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.finrank_le_sum_local_contributions (-(2 * X.K y)) q) :
    X.exists_residue_specialization y (place_interpolation_coeff X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.adj_100 (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.not_mem_iff_fixed.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold place_interpolation_coeff
  rw [ite_eq_right hc, zero_add, principal_part_sum_formula X M hinj _ hy, mul_assoc,
    (hC.field_algebra_condition_23 Ω F X y _ 0 (cs j y)).2]
  congr 1
  have coordinate_height_bound_one := hF.coord _ y (M.over_specialization y)
  have h_loc_8439 : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.valuation_eq_exp_neg_order] at coordinate_height_bound_one
    exact zero_ne_one coordinate_height_bound_one
  have h1 : y.finrank_le_sum_local_contributions (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.filtration_iff_le_valuation (div_ne_zero (hF.exists_transcendence_basis_of_valuations _) h_loc_8439), y.ord_div hM (hF.exists_transcendence_basis_of_valuations _) h_loc_8439, hF.exists_finite_bihomogeneous_relations _ y (M.over_specialization y), coordinate_height_bound_one]
  rw [hC.algebra_condition_2 Ω F X y _ _ coordinate_height_bound_one (y.place_order_antitone (le_of_eq (by ring)) (y.place_bound_const_mul hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [AnalyticLocalSection.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.exists_transcendence_basis_of_valuations (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem monodromy_comparison_of_interpolation (hC : Bou_101) {b : Valuation Ω ℝ≥0} (hF : WittCoordinateRelations X b M) {ρ : ℕ} {P : Finset S.monodromy_comparison_condition} (hsub : P ⊆ S.filtration_data_of_injective_cast)
    {io : S.monodromy_comparison_condition → Fin ρ} (h_loc_3846 : ∀ β, io (S.adj_100 β) = io β) {D : Finset (Place_1 Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.filtration_data_of_injective_cast) (cs : Fin ρ → Place_1 Ω F → Ω) {β : S.monodromy_comparison_condition} (hβ : β ∈ P) {y : Place_1 Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.finrank_le_sum_local_contributions (-(2 * X.K y)) q) :
    X.exists_residue_specialization y (place_interpolation_coeff X M P io D cs (M.sp y) j * q) = if j = io β then X.exists_residue_specialization y (comparison_scalar X M β * q) else 0 := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have h_loc_13390 := hsub hβ
  have h_loc_19208 := S.adjoint_mem_iff.2 h_loc_13390
  have house_zero_2 : X.exists_residue_specialization y 0 = 0 := by simpa using (hC.field_algebra_condition_23 Ω F X y 0 0 0).2
  rcases M.prime_extension_unique hy (M.over_specialization y) with e | e
  · unfold place_interpolation_coeff
    rw [e, vanishes_on_marked_fiber X M hD _ h_loc_13390, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, house_zero_2]
  · have hc : ((S.adj_100 β ∈ P ∨ S.adj_100 (S.adj_100 β) ∈ P) ∧ j = io (S.adj_100 β)) ↔ j = io β := by
      rw [S.pointwise_refl_eq_1, h_loc_3846]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold place_interpolation_coeff
    rw [e, vanishes_on_marked_fiber X M hD _ h_loc_19208, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β h_loc_13390
      have hxy0 : M.par β * M.par (S.adj_100 β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.finrank_le_sum_local_contributions (X.K y) (M.gen X β / (M.par β * M.par (S.adj_100 β))) := by
        rw [y.filtration_iff_le_valuation (div_ne_zero (hF.exists_transcendence_basis_of_valuations β) hxy0), y.ord_div hM (hF.exists_transcendence_basis_of_valuations β) hxy0, hM Ω F y _ _ hx hy',
          hF.exists_finite_bihomogeneous_relations β y hy, hF.clear β h_loc_13390 y hy, hF.clear _ h_loc_19208 y (M.over_transform_iff.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, comparison_scalar_adjoint X M hg hx hy' hxy, add_mul,
        (hC.field_algebra_condition_23 Ω F X y _ _ 0).1,
        hC.polynomial_algebra_condition_6 Ω F X y _ (y.place_order_antitone (le_of_eq (by ring)) (y.place_bound_const_mul hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, house_zero_2]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_subring_local_section_condition
