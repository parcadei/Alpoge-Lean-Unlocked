import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342
import P.BoundOfDisjointPrimeSupports_M17967

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.invariant_spanning_basis_change

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  {t : Ω} {X : Frame Ω F} {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}

theorem local_rank_bound_of_over (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.monodromy_comparison_condition} {x : Place_1 Ω F} (hx : M.Over x β) : x.finrank_le_sum_local_contributions 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.valuation_independence_1 L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.has_100.algebraic_extension_condition_1 Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.filtration_iff_le_valuation h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.filtration_iff_le_valuation hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem local_section_valuation_estimate (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : frame_valuation X 2 b.1 q ≤ 1) (β : S.monodromy_comparison_condition) : q * M.gen X β ^ 2 ∈ M.Pol_101 β := by
  have hc := (k.form.frame_valuation L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.valuation_independence_1 L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => local_rank_bound_of_over k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem one_mem_polynomial_atlas (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (β : S.monodromy_comparison_condition) : (1 : F) ∈ M.Pol_101 β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.constant_regular_at_place k.has_100.field_algebra_condition (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem polynomial_atlas_sub_mem (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) {β : S.monodromy_comparison_condition} {a a' : F} (ha : a ∈ M.Pol_101 β) (ha' : a' ∈ M.Pol_101 β) :
    a - a' ∈ M.Pol_101 β :=
  ⟨fun x hx => x.local_bound_sub k.has_100.intermediate_field_polynomial_condition_holds_6 k.has_100.to_add_valuation_1 (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [IsCurveFunctionField Ω F] in
theorem valuation_le_one_of_mem_closure (hM : IntegralProjectiveFamily X b.1 M) {β : S.monodromy_comparison_condition} {a : F} (ha : a ∈ M.Pol_101 β) {x : Place_1 Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.valuation_algebra_map_le_one _))

theorem place_val_linear_combination (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M) {β : S.monodromy_comparison_condition} {x : Place_1 Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.place_val_eq_zero_iff k.has_100 (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.has_value_at_add k.has_100.intermediate_field_polynomial_condition_holds_6 k.has_100.to_add_valuation_1 k.has_100.field_algebra_condition k.has_100.field_extension_condition_31
        (local_rank_bound_of_over k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (local_rank_bound_of_over k hB hM hs hx), ih, smul_mul_assoc,
      x.exists_integral_fraction_of_valuation_le_one k.has_100 _ (local_rank_bound_of_over k hB hM (hq j) hx)]

theorem exists_kernel_vector_or_bounded_multiplier (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M) {P : Finset S.monodromy_comparison_condition}
    (hP : w_arith.ValuedFieldExtensions_5.IntegralModelGeneration X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    IntermediateFieldIndependence_2.PeriodPairCorrespondence b.1 (frame_valuation X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.has_100.algebraic_field_condition_1 L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place_1 L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, com_102⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.valuation_independence_1 L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.complex_differentiable_iff_antilinear_zero X 3 i₀ s₃ = 0 := by simp [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply com_102
    rw [hg, (hM.ad_mul_vec_eq_zero_map _ 0 (by simp)).2 (by simp)]
    exact (P₀.place_val_eq_zero_iff k.has_100 (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.frame_valuation L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, div_eq_mul_inv]

theorem valuation_aeval_le (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M)
    (h_loc_3002 : IntermediateFieldIndependence_2.PeriodPairCorrespondence b.1 (frame_valuation X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.monodromy_comparison_condition}
    {x : Place_1 Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ frame_valuation X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := h_loc_3002
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests q (hs ▸ hq)
  rw [place_val_linear_combination k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact valuation_le_one_of_mem_closure hM (local_section_valuation_estimate k hB hM (hfR i) (hf.apply i).le β) hx

theorem effective_bound_of_prime_power_window (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M)
    (h_loc_3002 : IntermediateFieldIndependence_2.PeriodPairCorrespondence b.1 (frame_valuation X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.monodromy_comparison_condition}
    {x x' : Place_1 Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ frame_valuation X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (valuation_aeval_le k hB hM h_loc_3002 hq hx) (valuation_aeval_le k hB hM h_loc_3002 hq hx'))

theorem divided_difference_bound (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hM : IntegralProjectiveFamily X b.1 M) {P : Finset S.monodromy_comparison_condition}
    (hP : w_arith.ValuedFieldExtensions_5.IntegralModelGeneration X b.1 M P) : ∀ β ∈ P, S.adj_100 β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, wed_100⟩ := hP.free β hβ
  have ind_103 : β ∈ S.filtration_data_of_injective_cast := hP.sub hβ
  have eva_108 : S.adj_100 β ≠ β := by
    unfold FiniteFieldFamily.filtration_data_of_injective_cast at ind_103
    exact (Set.Finite.mem_toFinset _).1 ind_103
  have h1 := wed_100 β hβ
  have h2 := wed_100 (S.adj_100 β) hβ'
  simp only [↓reduceIte] at h1
  simp only [eva_108, ↓reduceIte] at h2
  rw [(k.model.finite_valuation_condition_8 L Ω F t hB X b S M hM.pre β ind_103).1, neg_sq] at h2
  have h3 := hM.reduction_val_transport b.2.1 (local_section_valuation_estimate k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem finrank_pos_of_monic_relation (k : w_arith.ValuedFieldExtensions_5.NormalLevelSubgroup) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 0 := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have hK := k.has_100.algebraic_extension_condition_2 Ω F X
  have hd := k.has_100.field_algebra_condition_16 Ω F ((2 : ℤ) • X.K + 0) (by
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hK, h0]
    have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hK, h0] at hR
  have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.invariant_spanning_basis_change
