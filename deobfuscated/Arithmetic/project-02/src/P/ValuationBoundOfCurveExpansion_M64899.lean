import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

namespace weighted_dimension_bound_1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem drop_eq_zero_of_bounds {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, exists_valuation_adapted_coordinates W j ∈ W := fun j => by
    unfold exists_valuation_adapted_coordinates
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have wed_100 : compact_chart_density_gluing Ω ν (exists_valuation_adapted_coordinates W) = compact_chart_density_gluing Ω ν' (exists_valuation_adapted_coordinates W) := by
    unfold compact_chart_density_gluing
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, wed_100, sub_self]

theorem valued_linear_form_bound (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (hlo_136 : Submodule.span Ω (Set.range η) = X.R 2 0) (h_loc_1051 : valued_family_condition b (frame_valuation X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (tangent_size_one_of_height_axioms : frame_valuation X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← hlo_136, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [h_loc_1051 c] at tangent_size_one_of_height_axioms
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans tangent_size_one_of_height_axioms) (hξ a j)

omit [Algebra L Ω] in
theorem local_section_linear_bound {S : FiniteFieldFamily L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AnalyticLocalSection Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hlo_136 : Submodule.span Ω (Set.range η) = X.R 2 0)
    (h_loc_1051 : valued_family_condition b (frame_valuation X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : submodule_dimension_bound_of_span X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ valuation_locus_1 X b M ∅ := fun j => by
    refine ⟨hlo_136 ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := h_loc_1051 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ affine_relation_bifiltration_transfer b (valuation_locus_1 X b M ∅) v := by
    intro v wed_100 a
    have eva_108 : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ valuation_locus_1 X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := wed_100
      rw [← hlo_136, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf eva_108 ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (valued_linear_form_bound X b η ξ hlo_136 h_loc_1051 hξ (hq i).1 (hq i).2.1 a)
  unfold submodule_dimension_bound_of_span
  rw [drop_eq_zero_of_bounds _ _ _ fun v wed_100 => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v wed_100 a)


theorem valuative_submodule_of_empty (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] {t : Ω} (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (X : Frame Ω F)
    (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b.1 M) (hn : S.filtration_data_of_injective_cast = ∅) : S.valuative_submodule_condition := by
  have h_loc_8599 : ∀ β, S.adj_100 β = β := fun β => by
    by_contra h
    have : β ∈ S.filtration_data_of_injective_cast := by
      unfold FiniteFieldFamily.filtration_data_of_injective_cast
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have exists_weighted_homogeneous_monic_relation := k.model.degree L Ω F t ht X b S M hM.pre
  have bounded_field_representation_one : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [h_loc_8599]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (bounded_field_representation_one j i) hj]
  have : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem valuation_bound_of_curve_expansion (hC : Bou_101) [IsCurveFunctionField Ω F] (P : Place_1 Ω F) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (n : ℕ) :
    P.finrank_le_sum_local_contributions 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.constant_regular_at_place hC.field_algebra_condition (1 : Ω), ?_⟩
    simpa using P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ih.1 ha, ?_⟩
    rw [P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ih.1 ha, ih.2]

theorem place_val_neg (hC : Bou_101) [IsCurveFunctionField Ω F] (P : Place_1 Ω F) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) :
    P.val (-a) = -P.val a := by
  apply P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
  have h := P.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (P.sub_residue_mem_next hC.field_extension_condition_31 ha)
  rw [map_neg]
  convert h using 1
  ring


theorem exists_cubic_section_at_place (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] {t : Ω} (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (X : Frame Ω F)
    (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b.1 M) (hB : S.valuative_submodule_condition) (x : Place_1 Ω F) :
    ∃ s ∈ X.R 3 0, frame_valuation X 3 b.1 s ≤ 1 ∧ x.finrank_le_sum_local_contributions 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.has_100
  obtain ⟨s, hs, hsn, h1⟩ := k.row_column_coordinate_polynomial L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.exists_uniform_section_coefficients, uniform_ideal_estimate.eval_two_relation_of_algebraic_coefficients] at h1
  have coordinate_height_bound_one : x.valuation_pow_degree_le_of_total_degree_le x.exists_bounded_homogeneous_reduction = 1 := x.rec_101 hC.algebraic_extension_condition_3
  obtain ⟨hD, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 x coordinate_height_bound_one
  have h_loc_8429 : x.valuation_pow_degree_le_of_total_degree_le (M.gen X (M.sp x)) = X.K x := (k.form.filtered_piece_le_homogeneous_image L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.finrank_le_sum_local_contributions (-(3 * X.K x)) s := by simpa using (hC.algebraic_extension_condition_1 Ω F _ s).1 hs x
  have eq_zero_of_rat_mul_integral : x.finrank_le_sum_local_contributions 0 (s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.ord_div hC.intermediate_field_polynomial_condition_holds_6 hs0 (zpow_ne_zero _ hD), x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hD]
    have := hsx.resolve_left hs0
    omega
  have log_height_linear_family : x.finrank_le_sum_local_contributions 0 (M.gen X (M.sp x) * X.D x.exists_bounded_homogeneous_reduction) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ hg0 hD, h_loc_8429]
    omega
  have h_loc_11950 : x.valuation_pow_degree_le_of_total_degree_le (s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ) = 0
    · rw [hf', Place_1.valuation_eq_exp_neg_order]
    have hle : 0 ≤ x.valuation_pow_degree_le_of_total_degree_le (s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ)) := eq_zero_of_rat_mul_integral.resolve_left hf'
    by_contra eva_108
    have hpos : 0 < x.valuation_pow_degree_le_of_total_degree_le (s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm eva_108)
    simp only [Place_1.exists_nonzero_coeff_expansion, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [Place_1.exists_nonzero_coeff_expansion, h_loc_11950] at h1
  simp only [sub_zero, Int.toNat_zero, Place_1.exists_extension_of_bounded_punctured, h_loc_11950, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.exists_bounded_homogeneous_reduction) ^ 3 := by
    field_simp
  have hp := valuation_bound_of_curve_expansion hC x log_height_linear_family 3
  rw [heq]
  refine ⟨by simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 eq_zero_of_rat_mul_integral hp.1, ?_⟩
  rw [x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 eq_zero_of_rat_mul_integral hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem exists_section_of_valuative_submodule (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] {t : Ω} (ht : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (X : Frame Ω F)
    (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b.1 M) (hB : S.valuative_submodule_condition) (β : S.monodromy_comparison_condition) :
    ∃ s ∈ X.R 3 0, frame_valuation X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.has_100
  obtain ⟨-, dimension_eq_1, polynomial_data_16, submodule_norm_bounds, -⟩ := k.form.filtered_piece_le_homogeneous_image L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.exists_strip_exp_power β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := exists_cubic_section_at_place k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have h_loc_25190 : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.adj_100 β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.filtration_data_of_injective_cast := by
          unfold FiniteFieldFamily.filtration_data_of_injective_cast
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.finite_valuation_condition_8 L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions (-(3 * X.K P)) s := fun P => by
    simpa using (hC.algebraic_extension_condition_1 Ω F _ s).1 hs P
  have wed_100 : ∀ i, M.complex_differentiable_iff_antilinear_zero X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold AnalyticLocalSection.complex_differentiable_iff_antilinear_zero at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.complex_differentiable_iff_antilinear_zero X 3 i s := rfl
      _ ≤ frame_valuation X 3 b.1 s := by
        rw [submodule_norm_bounds 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.Pol_101 β := by
    refine ⟨fun x' hx' => ?_, wed_100 _ (polynomial_data_16 β).1, wed_100 _ (polynomial_data_16 β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.finrank_le_sum_local_contributions (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 hg0, dimension_eq_1 β x' hx']; push_cast; rfl)
    simpa using x'.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (hsx x') h3
  have bounded_field_representation_one : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases h_loc_25190 with e | e
    · rw [e]; exact h1
    · rw [e, place_val_neg hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, bounded_field_representation_one] at hlt
  exact lt_irrefl _ hlt


end weighted_dimension_bound_1

open weighted_dimension_bound_1 in
theorem valuation_submodule_condition_holds : valuation_restriction_condition_68 := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have exi_136 := k.valuation_matrix_of_block_normal_form ht
  have h_loc_21325 : ∀ (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}, IntegralProjectiveFamily E.X b.1 M → S.valuative_submodule_condition →
      IntegralModelGeneration E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, exists_section_of_valuative_submodule k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.der_100 L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, h_loc_21325 b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.smooth_center_condition L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := integral_family_bound exi_136 (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine uniform_extension_mono (exi_136.both _ _ h1 (exi_136.both _ _ h2 h3)) fun b ⟨hG, h_loc_1051, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, h_loc_21325 b hM (valuative_submodule_of_empty k ht hg E.X b hM hn), hn, ?_⟩
    have h_loc_6880 : valued_family_condition b.1 (frame_valuation E.X 2 b.1) η := by
      simpa [witt_homogeneous_certificate.ν, hCX] using h_loc_1051
    rw [local_section_linear_bound E.X b.1 M η ξ hE.span h_loc_6880 fun a j => ?_]
    rw [← hE.filtered_piece_le_homogeneous_image]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
