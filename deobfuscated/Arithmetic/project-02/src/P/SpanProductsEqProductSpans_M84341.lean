import P.ExistsFiniteEvalExpansion_M19701
import P.ConstantMemAndEval_M50589

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open SaturatedSiegelFamilyData in
theorem polynomial_subfield_condition_holds : polynomial_subfield_condition_2 := by
  intro K _ _
  have h0 : frame_index_condition (0 : is_metric_interpolant K) := ⟨{1}, fun V => by simp [vanishing_bound_zero]⟩
  have h1 : ∀ D D' : is_metric_interpolant K, frame_index_condition D → frame_index_condition D' → frame_index_condition (D + D') := fun D D' ⟨S, h⟩ ⟨S', h'⟩ =>
    ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun V => by
      rw [vanishing_bound_add, h, h', Finset.sup_image, Finset.sup_product_left, mul_comm, ← RationalUltrascale.sup_product_valuation_mul]
      exact Finset.sup_congr rfl fun a _ => by simp [mul_comm (S'.sup _), ← RationalUltrascale.sup_product_valuation_mul]⟩
  have h2 : ∀ (q : ℚ) (D : is_metric_interpolant K), 0 ≤ q → frame_index_condition D → frame_index_condition (q • D) := fun q D hq ⟨S, h⟩ => by
    choose f hf using fun s : K => IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.den_pos
    refine ⟨S.image f, fun V => eq_of_pow_eq_pow q.den_ne_zero ?_⟩
    obtain ⟨s, hs, e⟩ := S.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => vanishing_bound_ne_zero D V (by
      simp [h, e, bot_eq_zero])) V.valuation
    have : (S.image f).sup V.valuation = V.valuation (f s) :=
      le_antisymm (Finset.sup_le fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← pow_le_pow_iff q.den_ne_zero, ← map_pow, ← map_pow, hf, hf, map_pow, map_pow]
        exact pow_le_pow_left₀ zero_le (e ▸ Finset.le_sup ha') _) (Finset.le_sup (Finset.mem_image_of_mem _ hs))
    rw [this, ← map_pow, hf, map_pow, ← e, ← h, ← vanishing_bound_nsmul, ← vanishing_bound_nsmul, smul_smul, Rat.den_mul_eq_num,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  refine ⟨fun ι _ s => ?_, h1, h2, fun D => ?_⟩
  · rw [exists_multiple_of_eigenvalue_mem]
    split_ifs
    · exact ⟨_, valuation_bound_single _⟩
    · exact h0
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, h0, by simpa using h0⟩
  | add f g hf hg =>
    obtain ⟨⟨D, a, b⟩, D', a', b'⟩ := And.intro hf hg
    exact ⟨D + D', h1 _ _ a a', by convert h1 _ _ b b' using 1; abel⟩
  | single S q =>
    refine ⟨|q| • Finsupp.single S 1, h2 _ _ (abs_nonneg q) ⟨_, valuation_bound_single S⟩, ?_⟩
    convert h2 _ _ (sub_nonneg.2 (le_abs_self q)) ⟨_, valuation_bound_single S⟩ using 1
    simp [sub_smul]

theorem span_products_eq_product_spans {K W : Type} [Field K] [AddCommGroup W] [Module K W] {V : ValuationSubring K} {S : Finset K} {a : K}
    (ha : a ≠ 0) (h : S.sup V.valuation = V.valuation a) (G : Set W) :
    Submodule.span V (Set.image2 (· • ·) (S : Set K) G) = map_aeval_eq_zero_of_ker_le V a G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (chart_bound_le_of_column_choice fun g hg => ?_)
  · rintro _ ⟨s, hs, g, hg, rfl⟩
    exact smul_mem_scaled_chart_1 ha ((valuation_aeval_le_pow V ha).1 (h ▸ Finset.le_sup hs)) hg
  · exact linear_mem_lifts_of_bounded (LinearMap.toSpanSingleton K W g) (fun s hs => Submodule.subset_span ⟨s, hs, g, hg, rfl⟩)
      ((mem_lattice_iff_valuation_le V S a).2 h.ge)

open SaturatedSiegelFamilyData in
theorem complex_series_value_1 : is_sum_of_terms := by
  intro K W _ _ _ _ G₁ G₂ D D₁ D₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  refine ⟨Finset.image₂ (· • ·) S₁ G₁ ∪ Finset.image₂ (· • ·) S₂ G₂, fun V u u₁ finite_index_system_data g g₁ g₂ => ?_⟩
  rw [exists_kernel_vector_or_bounded_multiplier, Finset.coe_union, Submodule.span_union, Finset.coe_image₂, Finset.coe_image₂,
    span_products_eq_product_spans (div_ne_zero (general_position_ne_zero g) (general_position_ne_zero g₁)) (by rw [← h₁, vanishing_bound_sub, map_div₀, general_position_iff.1 g, general_position_iff.1 g₁]),
    span_products_eq_product_spans (div_ne_zero (general_position_ne_zero g) (general_position_ne_zero g₂)) (by rw [← h₂, vanishing_bound_sub, map_div₀, general_position_iff.1 g, general_position_iff.1 g₂])]

open SaturatedSiegelFamilyData in
theorem valuation_norm_condition_holds_2 : valuation_norm_condition_3 := by
  intro o L Ω K _ _ _ _ _ t x hb hK B hI
  have := hK.closed
  have exists_extension_matrix_data : ∀ (D : is_metric_interpolant K) (S : Finset K), (∀ V, Over L Ω V → hom_100 D V = S.sup V.valuation) → bilinear_form_condition L Ω B D := by
    intro D S h N hN
    have hS : ∃ s ∈ S, s ≠ 0 := by
      by_contra! h0
      refine vanishing_bound_ne_zero D ⊤ ?_
      rw [h ⊤ fun _ => trivial]
      exact le_zero_iff.1 (Finset.sup_le fun s hs => by simp [h0 s hs])
    rw [hI.symm, (SamePowerClasses.polynomial_expression_bound_map_of_monomials (D' := Finsupp.single ⟨S, hS⟩ 1) fun V hV =>
      (h V hV).trans (valuation_bound_single ⟨S, hS⟩ V).symm).right hI, hI.symm]
    exact hI.valued_matrix_criterion_1 _ N hN
  refine ⟨fun D ⟨S, h⟩ => exists_extension_matrix_data D S fun V _ => h V, fun r G G' D D' ε e M hS he hM =>
    exists_extension_matrix_data _ (G'.image (e.coord (Fin.last r).castSucc)) fun V hV => ?_⟩
  have last : ∀ w, e.repr w (Fin.last _) = w.2 := fun w =>
    LinearMap.congr_fun (e.ext (f₁ := e.coord (Fin.last _)) (f₂ := LinearMap.snd K _ _) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Basis.coord_apply, Basis.repr_self, he.2]
        simp
      · rw [Basis.coord_apply, Basis.repr_self, he.1]
        simp [up, (Fin.castSucc_lt_last i).ne]) w
  obtain ⟨y, hy⟩ := exists_witt_coefficients_of_support_bound (M (Fin.last r).castSucc) V
  obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound D V
  obtain ⟨u', hu'⟩ := exists_witt_coefficients_of_support_bound D' V
  have u0 := general_position_ne_zero hu
  have h_loc_12120 := general_position_ne_zero hu'
  have frame_residual := general_position_ne_zero hy
  rw [vanishing_bound_add, vanishing_bound_sub, ← general_position_iff.1 hy, ← general_position_iff.1 hu, ← general_position_iff.1 hu', ← map_div₀, ← map_mul]
  refine le_antisymm ((mem_lattice_iff_valuation_le V _ _).1 ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨w, hw, h1, h2⟩ := hM.1 V hV _ y hy
    have := linear_mem_lifts_of_bounded (e.coord (Fin.last r).castSucc) (U := exists_kernel_vector_or_bounded_multiplier (G'.image (e.coord (Fin.last r).castSucc)) V)
      (fun s hs => Submodule.subset_span (Finset.mem_image_of_mem _ hs)) ((hS V hV u u' hu hu' (u⁻¹ • w)).2
        ⟨by rw [Prod.smul_snd, ← last, h1 _ (Fin.castSucc_lt_last _), smul_zero], by rwa [smul_inv_smul₀ u0]⟩)
    convert this using 1
    simp only [map_smul, Basis.coord_apply, h2, smul_eq_mul]
    ring
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2⟩ := (hS V hV u u' hu hu' (u'⁻¹ • g)).1 (by rw [smul_inv_smul₀ h_loc_12120]; exact Submodule.subset_span hg)
    have := hM.2 V hV _ y _ hy ⟨_, h2, fun j hj => by
      rw [show j = Fin.last _ from Fin.ext (by have := j.2; simp [Fin.lt_def] at hj ⊢; omega), last, Prod.smul_snd, h1,
        smul_zero], rfl⟩
    refine (valuation_aeval_le_pow V (mul_ne_zero (div_ne_zero frame_residual u0) h_loc_12120)).2 ?_
    convert this using 1
    simp only [map_smul, Basis.coord_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
