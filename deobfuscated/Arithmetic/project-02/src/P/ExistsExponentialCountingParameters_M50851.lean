import P.EtaleSolution_M83949

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial Module IntermediateFieldIndependence_2 DynamicalSetting_1 ValuedFieldExtensions_5 NumberFieldAbsoluteValue_3 SearchHeights_1 Encodable V.SchemeSetting_1
open scoped Classical

namespace MvPolynomialAbsoluteValue

theorem bounded_locus_mono_1 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (le : b ≤ b') : bounded_locus_condition b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem homogeneous_bound_ite_variable {V : Type} (q : Prop) (u : V) : primrec_homogeneous_vanishing_bound (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [primrec_homogeneous_vanishing_bound]
  · simp [primrec_homogeneous_vanishing_bound, support_X]

theorem iSup_eq_iSup_of_support_subset_range {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem period_embedding_reindex {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : period_embedding_of_projective_criterion L τ a = period_embedding_of_projective_criterion L τ fun i => a (e i) :=
  congrArg mul_volume_ball_le_lintegral_of_circle_average (funext fun b => congrArg Real.log
    (iSup_eq_iSup_of_support_subset_range (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem height_eq_of_zero_extension (hP : valued_extension_condition.AbsoluteValueExtensionLaws) {I ι : Type} [Finite I] [Finite ι] (a : ι → base_field) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → base_field} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : height_1 a = height_1 s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := exists_common_field_of_definition hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue base_field ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (iSup_eq_iSup_of_support_subset_range v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem restriction_ne_zero_of_support_subset_range {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (even_height_reindex : I → Fin r) (h_loc_17283 : J → Fin r)

def exists_exponential_counting_parameters : I ⊕ J → ℕ := Sum.elim (fun i => 2 * even_height_reindex i) fun j => 2 * h_loc_17283 j + 1

theorem counting_index_lt_twice_radius : ∀ v, exists_exponential_counting_parameters even_height_reindex h_loc_17283 v < 2 * r
  | .inl i => by have := (even_height_reindex i).2; simp only [exists_exponential_counting_parameters, Sum.elim_inl]; omega
  | .inr i => by have := (h_loc_17283 i).2; simp only [exists_exponential_counting_parameters, Sum.elim_inr]; omega

theorem counting_index_injective (hI : even_height_reindex.Injective) (blo_104 : h_loc_17283.Injective) : (exists_exponential_counting_parameters even_height_reindex h_loc_17283).Injective := by
  rintro (i | i) (j | j) h <;> simp only [exists_exponential_counting_parameters, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : even_height_reindex i = even_height_reindex j)]
  · omega
  · omega
  · rw [blo_104 (Fin.ext (by omega) : h_loc_17283 i = h_loc_17283 j)]

theorem generic_point_degree_comparison {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (exists_exponential_counting_parameters even_height_reindex h_loc_17283) → x u = 0) :
    (∀ i ∉ Set.range even_height_reindex, x (2 * i) = 0) ∧ ∀ i ∉ Set.range h_loc_17283, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [exists_exponential_counting_parameters, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem exists_bounded_projection_code {G : ℕ → ℕ} (hG : FormulaComplexityBounds G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : bounded_locus_condition c R) : ∃ E : List Sea_100,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ exists_exponential_counting_parameters even_height_reindex h_loc_17283) ∧
      ∀ u < 2 * r, u ∉ Set.range (exists_exponential_counting_parameters even_height_reindex h_loc_17283) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, counting_index_lt_twice_radius even_height_reindex h_loc_17283 v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (exists_exponential_counting_parameters even_height_reindex h_loc_17283) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact bounded_locus_mono_1 (h.exists_polynomial_lift_with_support e) (by omega)
      | some u => exact bounded_locus_mono_1 (hG.zero _ _ 2 (by convert homogeneous_bound_ite_variable _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (bounded_locus_mono_1 h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem exists_realization_with_prescribed_basis (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end MvPolynomialAbsoluteValue

open MvPolynomialAbsoluteValue in
theorem abs_integral_property : absolute_value_integral_bound := by
  rintro hP ⟨G, polynomial_atlas_data, hG⟩ - - ⟨W, ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, hB⟩, hW⟩ - hS P _ I J _ _ R m h_loc_6440 h_loc_15785 ⟨c, scaled_matrix_product_expansion, hc⟩ tm
  have span_pow_le_derivation_filtration := SublatticeShiftAndTailConditions.bounded_sum_of_computable coordinate_transform
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, SublatticeShiftAndTailConditions r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, h_loc_6440.2.add h_loc_15785.2, fun _ => rfl⟩
  replace scaled_matrix_product_expansion : SublatticeShiftAndTailConditions (α := P) c := scaled_matrix_product_expansion
  have t2 := (SublatticeShiftAndTailConditions.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((span_pow_le_derivation_filtration.comp (((polynomial_atlas_data.comp ((polynomial_atlas_data.comp ((scaled_matrix_product_expansion.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).counting_profile_condition_factorial.derivation_valuation_bound_mono, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : bounded_locus_condition (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.exists_polynomial_lift_with_support (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨even_height_reindex, hI⟩ := exists_realization_with_prescribed_basis (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨h_loc_17283, blo_104⟩ := exists_realization_with_prescribed_basis (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := exists_bounded_projection_code even_height_reindex h_loc_17283 hG d'
  let y : ℕ → base_field := Function.extend (exists_exponential_counting_parameters even_height_reindex h_loc_17283) (Sum.elim s t) 0
  have mixed_anticommutator_eq_scaled_delta (v) : y (exists_exponential_counting_parameters even_height_reindex h_loc_17283 v) = Sum.elim s t v := (counting_index_injective even_height_reindex h_loc_17283 hI blo_104).extend_apply _ _ v
  have frame_residual (u) (h : u ∉ Set.range (exists_exponential_counting_parameters even_height_reindex h_loc_17283)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := generic_point_degree_comparison even_height_reindex h_loc_17283 fun u _ => frame_residual u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, degree_budget⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * even_height_reindex i₀) ≠ 0 := fun h => hi₀ ((mixed_anticommutator_eq_scaled_delta (.inl i₀)).symm.trans h)
  have exists_square_decomposition_of_quartic : y (2 * h_loc_17283 j₀ + 1) ≠ 0 := fun h => degree_budget ((mixed_anticommutator_eq_scaled_delta (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x base_bound_of_witness lx => by
      obtain ⟨hx, smul_mixed_monomial_inl⟩ := (hE x).1 base_bound_of_witness
      obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := generic_point_degree_comparison even_height_reindex h_loc_17283 smul_mixed_monomial_inl
      rw [period_embedding_reindex τ _ even_height_reindex bracket_quadratic_form_le, period_embedding_reindex τ _ h_loc_17283 definable_formula_exists_arrays]
      refine hb L τ b _ (restriction_ne_zero_of_support_subset_range (fun i => x (2 * i)) even_height_reindex bracket_quadratic_form_le lx.1) _ (restriction_ne_zero_of_support_subset_range (fun i => x (2 * i + 1)) h_loc_17283 definable_formula_exists_arrays lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ exists_exponential_counting_parameters even_height_reindex h_loc_17283 = _ from funext mixed_anticommutator_eq_scaled_delta],
      fun u _ h => by rw [Function.comp, frame_residual u h, map_zero]⟩)
    ⟨⟨_, (even_height_reindex i₀).2, (map_ne_zero σ).2 l1⟩, _, (h_loc_17283 j₀).2, (map_ne_zero σ).2 exists_square_decomposition_of_quartic⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (even_height_reindex i₀).2, l1⟩, _, (h_loc_17283 j₀).2, exists_square_decomposition_of_quartic⟩ hn
  rw [height_eq_of_zero_extension hP _ even_height_reindex p1 (fun i => mixed_anticommutator_eq_scaled_delta (.inl i)) hs, height_eq_of_zero_extension hP _ h_loc_17283 p2 (fun i => mixed_anticommutator_eq_scaled_delta (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (exists_exponential_counting_parameters even_height_reindex h_loc_17283)
    · obtain ⟨v, wed_100⟩ := h
      exact .inr (.inr ⟨v, by rw [← wed_100, mixed_anticommutator_eq_scaled_delta]⟩)
    · exact .inl (frame_residual u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (mul_pair_indexed_matrix_apply (by rw [expression_bound_nat_cast]; omega))) 2))

end w_arith.EffectiveForm_1
