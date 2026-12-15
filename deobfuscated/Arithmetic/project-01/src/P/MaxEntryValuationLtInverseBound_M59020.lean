import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem bivariate_swap_map {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) :
    swap (H.map (mapRingHom j)) = (swap H).map (mapRingHom j) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial m r => simp only [map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

private theorem specialize_map_eq_map_specialize {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) (v : L) :
    exi_113 (H.map (mapRingHom j)) (j v) = (exi_113 H v).map j := by
  ext n
  simp [exi_113, eval_map]

private theorem max_101 {L : Type} [Field L] (j : L →+* Alg_100) (H : L[X][X]) (v : L)
    (h : ∀ y ∈ homogeneous_system_of_integral_extension (H.map (mapRingHom j)) (j v), y ∈ j.range) :
    (exi_113 H v).Splits ∧ ∀ r ∈ homogeneous_system_of_integral_extension H v, j r ∈ homogeneous_system_of_integral_extension (H.map (mapRingHom j)) (j v) := by
  unfold homogeneous_system_of_integral_extension at h ⊢
  rw [specialize_map_eq_map_specialize] at h ⊢
  have hs : (exi_113 H v).Splits := (IsAlgClosed.splits _).of_splits_map j fun a ha => h a (Multiset.mem_toFinset.2 ha)
  refine ⟨hs, fun r hr => ?_⟩
  rw [Multiset.mem_toFinset, hs.roots_map_of_injective j.injective]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hr)

theorem number_field_polynomial_bound_holds_8 : number_field_polynomial_bound_5 := by
  intro G V n
  have main : ∀ V : Finset Alg_100, ∃ Y : Finset Alg_100, ∀ (L : Type) [Field L] (j : L →+* Alg_100), (∀ y ∈ Y, y ∈ j.range) →
      ∀ H : L[X][X], H.map (mapRingHom j) = G → ∀ v, j v ∈ V → Wro_100 H n v := by
    induction n with
    | zero => exact fun V => ⟨∅, fun _ _ _ _ H _ v _ => wronskian_product_bounds_zero H v⟩
    | succ n ih =>
      intro V
      obtain ⟨Y, hY⟩ := ih (V.biUnion (homogeneous_system_of_integral_extension G) ∪ V.biUnion (homogeneous_system_of_integral_extension (swap G)))
      refine ⟨Y ∪ (V.biUnion (homogeneous_system_of_integral_extension G) ∪ V.biUnion (homogeneous_system_of_integral_extension (swap G))), fun L _ j hj H hH v wed_100 => ?_⟩
      have h_le_7456 : (swap H).map (mapRingHom j) = swap G := by rw [← bivariate_swap_map, hH]
      have m₁ : ∀ y ∈ homogeneous_system_of_integral_extension G (j v), y ∈ V.biUnion (homogeneous_system_of_integral_extension G) ∪ V.biUnion (homogeneous_system_of_integral_extension (swap G)) := fun y hy =>
        mem_union_left _ (mem_biUnion.2 ⟨_, wed_100, hy⟩)
      have m₂ : ∀ y ∈ homogeneous_system_of_integral_extension (swap G) (j v), y ∈ V.biUnion (homogeneous_system_of_integral_extension G) ∪ V.biUnion (homogeneous_system_of_integral_extension (swap G)) := fun y hy =>
        mem_union_right _ (mem_biUnion.2 ⟨_, wed_100, hy⟩)
      obtain ⟨a₁, a₂⟩ := max_101 j H v (by rw [hH]; exact fun y hy => hj y (mem_union_right _ (m₁ y hy)))
      obtain ⟨b₁, b₂⟩ := max_101 j (swap H) v (by rw [h_le_7456]; exact fun y hy => hj y (mem_union_right _ (m₂ y hy)))
      rw [hH] at a₂
      rw [h_le_7456] at b₂
      have := hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH
      exact (exists_wronskian_product_bounds H n v).2 ⟨a₁, b₁, fun r hr => this r (m₁ _ (a₂ r hr)), fun r hr => this r (m₂ _ (b₂ r hr))⟩
  obtain ⟨Y, hY⟩ := main V
  refine ⟨Y ∪ G.support.biUnion fun a => (G.coeff a).support.image (G.coeff a).coeff, fun L _ j hj => ?_⟩
  obtain ⟨H, hH⟩ : G ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    have : G.coeff a ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro b
      by_cases h : (G.coeff a).coeff b = 0
      · exact ⟨0, by rw [h, map_zero]⟩
      · exact hj _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_support_iff.2 fun h' => h (by rw [h', coeff_zero]),
          mem_image.2 ⟨b, mem_support_iff.2 h, rfl⟩⟩))
    exact this
  exact ⟨H, hH, hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH⟩

theorem addition_formula_derivatives : absolute_value_bound_condition → coordinate_degree_condition → paired_coordinate_locus_1 → type_a_root_number_field_polynomial_condition → number_field_polynomial_bound_5 → LocalGeneratingSystemBounds := by
  intro field_condition_7 s1 s2 field_condition_of_matrix_valuation number_field_polynomial_bound_holds_8 K _ _ σ σ' P U X t hD hU hT hS
  have hm := P.thr_100
  by_cases hX : P.m + 1 ≤ X.card
  swap
  · refine ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, ?_, fun x hx => absurd hx (notMem_empty x)⟩
    have hM' : 0 < P.M' := lt_of_lt_of_le (by have := P.hQ; have := P.hD; positivity) P.hM'
    have hN : 0 < P.N := lt_of_lt_of_le (by positivity) P.hN
    have : 2 * P.m ≤ 2 * P.m * P.N := Nat.le_mul_of_pos_right _ hN
    omega
  have mk : ∀ Y : Finset Alg_100, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* Alg_100) (S : ResidueDerivationData K L),
      (∀ y ∈ Y, y ∈ j.range) ∧ S.P = P ∧ S.X = X ∧ S.t = t ∧ (∀ x, j (S.s x) = σ x) ∧ ∀ x, j (S.s' x) = σ' x := by
    intro Y
    obtain ⟨L, _, _, j, s, s', hs, hs', hY, Λ, hΛ⟩ := hT Y
    obtain ⟨A, hA⟩ := hS L s
    obtain ⟨A', hA'⟩ := hS L s'
    have entry_condition : (0 : ℝ) < P.Q := by exact_mod_cast P.hQ
    refine ⟨L, inferInstance, inferInstance, j, ⟨P, U * finrank ℚ L, s, s', Λ, A, A', X, t, hD,
      le_mul_of_one_le_left (Nat.cast_nonneg _) hU, ?_, hX, hA, hA'⟩, hY, rfl, rfl, rfl,
      fun x => DFunLike.congr_fun hs x, fun x => DFunLike.congr_fun hs' x⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ entry_condition] at hΛ
    linarith
  have eval_jacobian_minor : ∀ (L : Type) [Field L] (j : L →+* Alg_100) (H : L[X][X]) (x y : L),
      ev (H.map (mapRingHom j)) (j x, j y) = 0 ↔ ev H (x, y) = 0 := fun L _ j H x y => by
    simp only [ev, map_mapRingHom_evalEval, map_eq_zero]
  have inj : ∀ (L : Type) [Field L] (j : L →+* Alg_100), Function.Injective (mapRingHom j) := fun L _ j =>
    Polynomial.map_injective j j.injective
  have h_loc_13183 : ∀ (L : Type) [Field L] (j : L →+* Alg_100) (H : L[X][X]),
      H.map (mapRingHom j) ∈ box P.m P.m ↔ H ∈ box P.m P.m := fun L _ j H => by
    rw [(field_condition_7 Alg_100 P.m P.m 0 0 _ 0).2.2.2.2.2.1, (field_condition_7 L P.m P.m 0 0 _ 0).2.2.2.2.2.1,
      natDegree_map_eq_of_injective (inj L j)]
    simp only [coeff_map, coe_mapRingHom, natDegree_map]
  obtain ⟨L₁, _, _, j₁, S₁, -, rfl, rfl, rfl, k₁, k₁'⟩ := mk ∅
  obtain ⟨τ, A, hA⟩ := s1 K L₁ S₁
  obtain ⟨EvenAutomorphicFunctionConditions, h0, hb, wed_100⟩ := s2 K L₁ S₁ τ A hA
  obtain ⟨Y, hY⟩ := number_field_polynomial_bound_holds_8 (EvenAutomorphicFunctionConditions.map (mapRingHom j₁)) (S₁.X.image σ ∪ S₁.X.image σ') (2 * S₁.P.m + 2)
  obtain ⟨L, _, _, j, S, hj, component_mul_projection_apply, residue_coordinate_1, exists_unique_adic_variable_lift, k, k'⟩ := mk Y
  obtain ⟨H, hH, hle_126⟩ := hY L j hj
  have tr : ∀ x, ev EvenAutomorphicFunctionConditions (S₁.coefficient_bound_of_algebraic_independence x) = 0 → ev H (S.coefficient_bound_of_algebraic_independence x) = 0 := fun x h => by
    refine (eval_jacobian_minor L j H _ _).1 ?_
    rw [hH, k, k', ← k₁, ← k₁']
    exact (eval_jacobian_minor L₁ j₁ EvenAutomorphicFunctionConditions _ _).2 h
  have hp : S.EventualResidueModel H := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (Polynomial.map_ne_zero_iff (inj L₁ j₁)).2 h0 (by rw [← hH, Polynomial.map_zero])
    · rw [component_mul_projection_apply, ← h_loc_13183 L j, hH, h_loc_13183]; exact hb
    · rw [residue_coordinate_1, exists_unique_adic_variable_lift]; exact fun x hx => ⟨tr _ (wed_100 x hx).1, tr _ (wed_100 x hx).2⟩
    · rw [residue_coordinate_1, component_mul_projection_apply]
      exact fun x hx => ⟨hle_126 _ (by rw [k]; exact mem_union_left _ (mem_image_of_mem _ hx)),
        hle_126 _ (by rw [k']; exact mem_union_right _ (mem_image_of_mem _ hx))⟩
  obtain ⟨a, b, c, e, eva_108, X', hX', hc, hr⟩ := field_condition_of_matrix_valuation K L S H hp
  · rw [component_mul_projection_apply, residue_coordinate_1] at hc
    rw [residue_coordinate_1] at hX'
    refine ⟨j a, j b, j c, j e, by simpa only [map_eq_zero] using eva_108, X', hX', hc, fun x hx => ?_⟩
    have := congrArg j (hr x hx)
    simpa only [map_add, map_mul, map_zero, k, k'] using this

end NumberFieldPolynomials_1.RationalBoxApproximation
