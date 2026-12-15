module
public import P.ToProperIntegralVariety_M25134
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Module TopologicalSpace w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace arithmetic_scheme_condition_reduction

private theorem torsion_phase_scale_comparison {k : Type} [Field k] (V : ProperIntegralVariety k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {h_loc_16306 : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : h_loc_16306 ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • h_loc_16306 = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' h_loc_16306 h₀).1 hfin ω

private theorem finite_support_log_sup_norm (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : Place_1 F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem finite_support_log_place_bound (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : Place_1 F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [Place_1.bound]; rw [h]; simp]
  exact Real.log_one

private theorem log_place_bound_nonneg (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F]
    (w : Place_1 F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem finsum_add_add_smul_add {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem finite_support_add_add_smul_add {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end arithmetic_scheme_condition_reduction

open arithmetic_scheme_condition_reduction in
theorem arithmetic_geometry_reduction_1 : arithmetic_scheme_condition_reduction := by
  intro hPL h_le_3977 h_le_1248 hCE hSB hHG h_ne_zero_1173 h_loc_5254 h_loc_11879 h_le_2196 h_loc_18133 h_mem_130 h_loc_22355 h_loc_17346 k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, h_loc_16306, hK⟩ := hCE k (to_proper_integral_variety V)
  obtain ⟨D', h_arg_6929, h_arg_9094, h_arg_11850⟩ := h_loc_11879 k (to_proper_integral_variety V) D hD
  obtain ⟨A, h_le_1613, h_arg_9849⟩ := h_le_2196 k V
  obtain ⟨h_loc_24946, h_loc_4966⟩ := h_le_3977 k (to_proper_integral_variety V) K
  obtain ⟨number_field_log_bound, h_le_8600⟩ := h_le_3977 k (to_proper_integral_variety V) D'
  obtain ⟨legendre_parameter, h_loc_10252⟩ := h_le_3977 k (to_proper_integral_variety V) A
  choose f hf using fun i => torsion_phase_scale_comparison (to_proper_integral_variety V) (h_loc_5254 k _) hK.1 (ω i)
  have h_loc_2874 : ∀ i x, formal_series_relation x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    h_mem_130 k V D K D' A h_loc_16306 a (f i) hK h_arg_6929 h_le_1613 (by rw [hf i]; exact hω i)
  have h_loc_19344 : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (to_proper_integral_variety V).FieldValuedPoint F)
        (w : Place_1 F), P.pt ∉ Z → Real.log (w.norm (P.value_1 (f i))) ≤
          h_loc_24946 F P w + number_field_log_bound F P w + a * legendre_parameter F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, int_109, hb⟩ := hSB k (to_proper_integral_variety V) (Fin 3) ![K, D', A] ![h_loc_24946, number_field_log_bound, legendre_parameter]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [h_loc_4966, h_le_8600, h_loc_10252]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change formal_series_relation x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact h_loc_2874 i x)
    refine ⟨Z, M, int_109, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * h_loc_24946 F P w + ((1 : ℤ) : ℝ) * number_field_log_bound F P w + ((a : ℤ) : ℝ) * legendre_parameter F P w + _ = _
    push_cast
    ring
  choose integral_matrix_candidates entrywise_finite_place_sum h_le_7113 hMs using h_loc_19344
  obtain ⟨dedekind_valuation, double_le_scaled_pow, h_loc_369⟩ := h_ne_zero_1173 k (to_proper_integral_variety V)
  obtain ⟨matrix_coefficient_family_1, h_loc_8499, hu⟩ := dedekind_valuation ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.diagonal_generator_ne_zero_1 i) (V.diagonal_generator_ne_zero_1 0) hi)
  obtain ⟨h_arg_13457, h_loc_12289, hKs⟩ := double_le_scaled_pow K
  obtain ⟨ideal_measure_space, h_mem_405, hAs⟩ := double_le_scaled_pow A
  obtain ⟨bivariate_point_condition, mul_pair_matrix_eq_mul_single, h_le_7942, hB⟩ := h_loc_22355 k V D D' number_field_log_bound hD h_arg_6929 h_le_8600
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.exists_chart_for_parameter_fiber b).1 ∧
      is_unit_at (V := to_proper_integral_variety V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.exists_chart_mem x
    ⟨b, hb, h_le_1613 b x hb⟩
  have h_loc_17298 : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.diagonal_generator_ne_zero_1 0
    have := V.diagonal_generator_ne_zero_1 b
    have := A.cartier_eqn_ne_zero x
    field_simp
  obtain ⟨multivariate_polynomial_condition_3, residue_specialization_index, analytic_matrix_condition_17, h_arg_3038, hH⟩ := hHG k (to_proper_integral_variety V) A legendre_parameter (V.M + 1)
    (fun i => V.coord i / V.coord 0) h_loc_10252
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, h_loc_17298 x b i]
      exact (localRing_1 x).mul_mem ((V.mem_chart_iff_exists_polynomial b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [h_loc_17298 x b b, div_self (V.diagonal_generator_ne_zero_1 b), one_mul]
      exact hu.exi_104)
  obtain ⟨h_arg_6564, h_arg_7761, h_arg_8133⟩ := h_loc_369 {i // f i ≠ 0} integral_matrix_candidates h_le_7113
  obtain ⟨complex_coordinate_admissibility, h_loc_6571, h_arg_10680⟩ := h_loc_17346 k (to_proper_integral_variety V) K A 1 (fun _ => D') ⟨h_loc_16306, hK⟩ h_arg_9849
    (fun _ => h_arg_9094) r ε hε
  obtain ⟨Z, int_109, h_le_6929⟩ := h_loc_369 (Fin 7) ![complex_coordinate_admissibility, h_arg_6564, matrix_coefficient_family_1, h_arg_13457, ideal_measure_space, bivariate_point_condition, multivariate_polynomial_condition_3]
    (by intro i; fin_cases i; exacts [h_loc_6571, h_arg_7761, h_loc_8499, h_loc_12289, h_mem_405, h_le_7942, h_arg_3038])
  obtain ⟨C₁, hC₁⟩ := h_arg_10680 h_loc_24946 legendre_parameter (fun _ => number_field_log_bound) h_loc_4966 h_loc_10252 (fun _ => h_le_8600)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, entrywise_finite_place_sum i : ℕ+) : ℕ) + Real.log (mul_pair_matrix_eq_mul_single : ℕ)) +
    (a + ε) * analytic_matrix_condition_17, int_109, ?_⟩
  intro F _ _ _ hr P h_loc_3635 h_loc_22298 y z hy hz
  have hnot : ∀ i, P.pt ∉ ![complex_coordinate_admissibility, h_arg_6564, matrix_coefficient_family_1, h_arg_13457, ideal_measure_space, bivariate_point_condition, multivariate_polynomial_condition_3] i := fun i h => h_loc_3635 (h_le_6929 i h)
  obtain ⟨P', h_arg_6124, hP'⟩ := h_loc_18133 k V F P
  have h_loc_4065 : P'.pt ∉ complex_coordinate_admissibility := h_arg_6124 ▸ hnot 0
  have h_loc_22168 : P'.pt ∉ h_arg_6564 := h_arg_6124 ▸ hnot 1
  have h_loc_14659 : P'.pt ∉ matrix_coefficient_family_1 := h_arg_6124 ▸ hnot 2
  have hPK : P'.pt ∉ h_arg_13457 := h_arg_6124 ▸ hnot 3
  have h_loc_6093 : P'.pt ∉ ideal_measure_space := h_arg_6124 ▸ hnot 4
  have h_loc_24806 : P'.pt ∉ bivariate_point_condition := h_arg_6124 ▸ hnot 5
  have h_loc_14008 : P'.pt ∉ multivariate_polynomial_condition_3 := h_arg_6124 ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.diagonal_generator_ne_zero_1 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.diagonal_generator_ne_zero_1 0)])
  obtain ⟨c', hc', bounded_integral_weighted_coeff⟩ := hP' (Fin (N + 1)) _ h_loc_16306 f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have h_loc_8439 : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.value_1 (f i)) ≠ 0 := fun h => h_loc_8439 (by
    rw [bounded_integral_weighted_coeff]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have h_loc_3417 : P'.value_1 0 = 0 := by simpa using P'.homogeneous_coeff_scalar_tower 0
  have h_loc_9470 : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have h_loc_1230 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := h_le_1248 k _ K h_loc_24946 h_loc_4966 F P' fun h => hPK (hKs h)
  have h_loc_15195 := h_le_1248 k _ D' number_field_log_bound h_le_8600 F P' (by rw [h_arg_11850, h_arg_6124]; exact h_loc_22298)
  have hsA := h_le_1248 k _ A legendre_parameter h_loc_10252 F P' fun h => h_loc_6093 (hAs h)
  have h_loc_6206 : ∀ (w : Place_1 F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (entrywise_finite_place_sum j)) ≤ Real.log (w.bound (∏ i, entrywise_finite_place_sum i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ entrywise_finite_place_sum (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (entrywise_finite_place_sum j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, entrywise_finite_place_sum i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have h_loc_5752 : ∀ w : Place_1 F, Real.log (⨆ i, w.norm (P'.value_1 (f i))) ≤
      h_loc_24946 F P' w + number_field_log_bound F P' w + a * legendre_parameter F P' w + Real.log (w.bound (∏ i, entrywise_finite_place_sum i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.value_1 (f i)) = ⨆ j, w.norm (P'.value_1 (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have h_loc_18471 : P'.value_1 (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.value_1 (f j) = 0
      have hle : w.norm (P'.value_1 (f j)) ≤ w.norm (P'.value_1 (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.value_1 (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => h_loc_18471 (by rw [h, h_loc_3417])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => h_loc_22168 (h_arg_8133 ⟨i, hfi⟩ h)).trans
      (by linarith [h_loc_6206 w ⟨i, hfi⟩])
  have hsN := finite_support_log_place_bound hPL (F := F) (∏ i, entrywise_finite_place_sum i)
  have e1 : Height.logHeight z = ∑ᶠ w : Place_1 F, Real.log (⨆ i, w.norm (P'.value_1 (f i))) := by
    rw [bounded_integral_weighted_coeff, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : Place_1 F, Real.log (⨆ i, w.norm (P'.value_1 (f i))) ≤ ∑ᶠ w, h_loc_24946 F P' w +
      ∑ᶠ w, number_field_log_bound F P' w + a * ∑ᶠ w, legendre_parameter F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, entrywise_finite_place_sum i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, entrywise_finite_place_sum i), ← finsum_add_add_smul_add (a : ℝ) hsK h_loc_15195 hsA hsN]
    exact finsum_le_finsum (finite_support_log_sup_norm hPL fun i => P'.value_1 (f i))
      (finite_support_add_add_smul_add _ hsK h_loc_15195 hsA hsN) h_loc_5752
  obtain ⟨h_loc_9449, h_mem_1474⟩ := hB F P' c h_loc_24806 hc
  let T : Finset (Place_1 F) :=
    Finset.univ.image Sum.inl ∪ h_loc_9449.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have h_le_5949 : ∑ w ∈ T, w.log_residue_norm = ∑ v ∈ h_loc_9449.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.ideal_sheaf_height D y =
      (∑ v ∈ h_loc_9449.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [ProperIntegralSchemeData.ideal_sheaf_height, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ h_loc_9449
  have h_le_1957 : ∀ w, number_field_log_bound F P' w ≤ (T : Set (Place_1 F)).indicator (number_field_log_bound F P') w +
      Real.log (w.bound mul_pair_matrix_eq_mul_single) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [log_place_bound_nonneg hPL w mul_pair_matrix_eq_mul_single]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine h_mem_1474 w fun h_loc_10644 => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, h_loc_9449.mem_toFinset.2 h_loc_10644, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have h_mem_2399 : (Function.support ((T : Set (Place_1 F)).indicator (number_field_log_bound F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have h_loc_7909 := finite_support_log_place_bound hPL (F := F) mul_pair_matrix_eq_mul_single
  have spe_100 : ∑ᶠ w, number_field_log_bound F P' w ≤ ∑ w ∈ T, number_field_log_bound F P' w + 2 * finrank ℚ F * Real.log (mul_pair_matrix_eq_mul_single : ℕ) := by
    rw [← (hPL F).2.2.2.1 mul_pair_matrix_eq_mul_single, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib h_mem_2399 h_loc_7909]
    exact finsum_le_finsum h_loc_15195 ((h_mem_2399.union h_loc_7909).subset (Function.support_add _ _)) h_le_1957
  have finite_prime_condition_of_max_valuation_diff : (∑ᶠ w, h_loc_24946 F P' w) / finrank k F + (∑ w ∈ T, number_field_log_bound F P' w - ∑ w ∈ T, w.log_residue_norm) /
      finrank k F ≤ relative_discriminant_height k F + ε * ((∑ᶠ w, legendre_parameter F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' h_loc_4065 T fun _ => 0
  have integral_polynomial_hypothesis_of_aux_conditions : (∑ᶠ w, legendre_parameter F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + analytic_matrix_condition_17 := by
    have h := (abs_le.1 (hH F P' h_loc_14008).2).2
    unfold local_model.height_1 at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold relative_discriminant_height at finite_prime_condition_of_max_valuation_diff
  rw [htc, e1, ← h_le_5949]
  have key : (∑ᶠ w : Place_1 F, Real.log (⨆ i, w.norm (P'.value_1 (f i)))) / finrank k F ≤
      (∑ᶠ w, h_loc_24946 F P' w) / finrank k F + (∑ w ∈ T, number_field_log_bound F P' w) / finrank k F +
        a * ((∑ᶠ w, legendre_parameter F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, entrywise_finite_place_sum i : ℕ+) : ℕ) + Real.log (mul_pair_matrix_eq_mul_single : ℕ)) := by
    rw [div_le_iff₀ h_loc_9470, add_mul, add_mul, add_mul, div_mul_cancel₀ _ h_loc_9470.ne',
      div_mul_cancel₀ _ h_loc_9470.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ h_loc_9470.ne']
    rw [h_loc_1230] at e2 spe_100
    nlinarith
  have eval_zero_combination_eq_sq : (a + ε) * ((∑ᶠ w, legendre_parameter F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * analytic_matrix_condition_17 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left integral_polynomial_hypothesis_of_aux_conditions (by positivity)
  rw [sub_div] at finite_prime_condition_of_max_valuation_diff
  linarith

end w_arith.MonotoneChainCompleteness
