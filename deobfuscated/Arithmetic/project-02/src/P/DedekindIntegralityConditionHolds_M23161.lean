import P.IsDedekindOrder_M64888
import P.PolynomialBoundOfRadialContraction_M07521

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.PrimeDegreeBounds

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition ConePolynomialSystem global_absolute_value_bound_holds EffectiveForm_1
open scoped Classical

theorem exists_uniform_galois_plane_bound (G : ConePolynomialSystem.ValuationGrowthHypotheses) (fn : embedding_order_of_pair_size) (gb : arithmetic_abs_condition) (pi : uniform_marked_node_evaluation_bound) :
    ∃ c₀ : ℕ × ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c₀ ∧ ∀ N₀ N m r : ℕ, m * N₀ ^ 2 + N₀ ≤ N → 0 < m → ∃ A : ℝ, A = c₀ (N₀, m, r) ∧
    uniform_galois_plane_property fun F K _ _ _ _ _ _ P => ∀ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ),
      MarkedNodePair P X b N₀ → finrank base_field (X.R m 0) = r → FiniteSetWithZeroAndFinset X b N m V → number_field_descent fun E _ _ _ =>
        ∀ (C : SmoothCurve_1 E) (j : C.field →+* K), ScaledFiltrationCompatibility C j → (∀ y, P.cartier_image_condition F y → y ∈ Set.range j) →
          absolute_height_threshold E (Set.range j) X m (finrank ℚ E * (V + A)) := by
  obtain ⟨c, pl, ch, dl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨G.has_100, G.place, G.extend_absolute_value, G.matrix_absolute_value_condition⟩
  obtain ⟨c₁, t₁, pi⟩ := pi
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * (c₁ (p.1, p.2.1 * 2) +
    (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial), SublatticeShiftAndTailConditions.bounded_sum_absolute_value_add (SublatticeShiftAndTailConditions.bounded_sum_log (by fun_prop))
      (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_add (by fun_prop) (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) (SublatticeShiftAndTailConditions.bounded_sum_log (by fun_prop))))),
    fun N₀ N m r hN hm => ?_⟩
  obtain ⟨A, e₁, hA, hinf⟩ := pi N₀ (m * 2) (by omega)
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log r.factorial + r * (A + k * Real.log N₀.factorial), by rw [e₁], ?_⟩
  clear e₁
  rintro F K _ _ _ _ _ _ n P X s b V hP hr ⟨r₀, f₀, Z, i₀, s₀, hV⟩ E _ _ _ C j hj log_height_rat_cast_le_1 r₁ f γ γ' hf
  obtain rfl : r = r₀ := by rw [← hr, ← s₀, finrank_span_eq_card i₀, Fintype.card_fin]
  obtain rfl : r = r₁ := by rw [← hr, ← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have m₀ : ∀ i, f₀ i ∈ X.R m 0 := fun i => s₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → base_field, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun base_field).1 (s₀ ▸ hmem i)
  set D := (Matrix.of M).det with h_loc_18705
  have hD : D ≠ 0 := fun e => by
    obtain ⟨a, h0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    refine h0 (funext (Fintype.linearIndependent_iff.1 hf.basis.1 a ?_))
    simp only [← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, show ∑ i, a i * M i l = 0 from congrFun ha l, zero_smul]
  have pd : ∀ (v : AbsoluteValue base_field ℝ) (Q : Fin r → Place_1 base_field K), (∀ j, (Q j).finrank_le_sum_local_contributions 0 X.x) →
      frame_local_height v X b m f Q = v D * frame_local_height v X b m f₀ Q := fun v Q hQ => by
    rw [← place_matrix_compatibility c ch.eq hP.branch v hm m₀ _ hQ]
    exact congrArg (frame_local_height v X b m · Q) (funext fun i => (hM i).symm)
  obtain ⟨Z', hZ'⟩ := gb N₀ N m K X s b hP.branch hP.le hN hm r f₀ i₀ m₀
  obtain ⟨E', _, _, _, hE, int_109⟩ := (pl.plain E).2.1 (insert D (Z ∪ Z'))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  obtain ⟨g1, g2⟩ := hZ' E' fun a ha => int_109 a (by simp [ha])
  have gp : ∀ (v : AbsoluteValue E' ℝ) (v' : AbsoluteValue base_field ℝ), (∀ a, v' (up a) = v a) →
      0 < weighted_coordinate_height v' X b N m f₀ := fun v v' h => by
    obtain ⟨δ, hδ⟩ := g2 v
    exact pos_of_mul_pos_right (one_pos.trans_eq (hδ v' h).1.symm) (v.nonneg _)
  have ist_101 : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      -Real.log (weighted_coordinate_height (T.inf v) X b N m f₀) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := fun Q hQ => (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A)
      hm (Real.exp_pos _).le hmem ?_ Q hQ).1
    · have hp := InfinitePlace.pos_iff (w := B.inf v).2 (hf.inf (B.inf v)).1
      have h' := exists_valuation_unit_family hp ((T.inf v).pos hD) (gp v.1 _ (T.inf_eq v)) (weighted_height_le_of_local_bounds (by positivity) (by positivity)
        fun Q hQ => (h Q hQ).trans_eq' (by rw [det_lift_matrix, B.inf_eq, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m log_height_rat_cast_le_1 hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.finrank_le_sum_local_contributions 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.residue_congr_mul c.intermediate_field_polynomial_condition_holds_6 c.to_add_valuation_1 c.field_algebra_condition c.field_extension_condition_31 h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have abv_100 : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have ite_101 : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + -Real.log (weighted_coordinate_height (T.fin v) X b N m f₀) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have wed_100 : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.exists_finite_homogeneous_equations, up, map_natCast (algebraMap E' base_field)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.exists_finite_homogeneous_equations v⟩
    have h := fun Q hQ => (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q hQ).2 (hT.fin v)
    · have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := exists_valuation_unit_family (Real.rpow_pos_of_pos hp (B.t v)) ((T.fin v).pos hD) (gp v.1 _ (T.exists_finite_homogeneous_equations v))
        (weighted_height_le_of_local_bounds (by positivity) (by positivity)
          fun Q hQ => (h Q hQ).trans_eq' (by rw [det_lift_matrix, B.exists_finite_homogeneous_equations, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, wed_100, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := int_109 D (Finset.mem_insert_self _ _)
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * height_1 fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 : (Function.support fun v => -Real.log (weighted_coordinate_height (T.fin v) X b N m f₀)).Finite :=
    (g1 T).subset fun l hl e => hl (by simp only [e, Real.log_one, neg_zero])
  have mul_vec_eq_zero_of_det_ne_zero := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have mem_subfield_of_algebraic_sequence : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v wed_100 =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul wed_100) rfl
  obtain ⟨S, hS⟩ := (((mem_subfield_of_algebraic_sequence.union s1.1).union mul_vec_eq_zero_of_det_ne_zero.1).union s2).exists_finset_coe
  have e1 := B.infinite_place_test fun l => Real.log (l (γ l).det)
  have e2 := B.finite_place_fiber_formula _ u1
  have spe_100 := s1.2
  have finite_prime_condition_of_max_valuation_diff := mul_vec_eq_zero_of_det_ne_zero.2
  have integral_polynomial_hypothesis_of_aux_conditions := hV E' T fun a ha => int_109 a (by simp [ha])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.lie_word_functional_of_graph_condition, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at spe_100
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at finite_prime_condition_of_max_valuation_diff
  rw [Ext.lie_word_functional_of_graph_condition, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inr h)] at integral_polynomial_hypothesis_of_aux_conditions
  have derivation_coordinate_eq_sum := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (ist_101 v) (Nat.cast_nonneg v.mult)
  have deriv_eq_sub_base_value := Finset.sum_le_sum (s := S) fun v _ => ite_101 v
  have coordinate_ratio_bound : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, coordinate_ratio_bound] at derivation_coordinate_eq_sum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, finite_prime_condition_of_max_valuation_diff] at deriv_eq_sub_base_value
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [valued_extension_condition.compact_chart_density_gluing, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem finite_bound_of_radial_contraction (G : ConePolynomialSystem.ValuationGrowthHypotheses) (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (pi : uniform_marked_node_evaluation_bound) (lo : dedekind_model_condition) : dedekind_residue_condition_9 := by
  have gb := local_bound_of_norm_estimates_holds G.has_100 G.extend_absolute_value.eq (subfield_absolute_value_1 G.has_100 G.val) arithmetic_absolute_value
  have mul_idempotent_both := scheme_property_of_intermediate_field G.scheme_absolute_value_data
  have tendsto_coeff_sum_smul := ring_property_of_valuation G.has_100 G.place G.scheme_absolute_value_data G.place_condition_1 G.exists_galois_extension_of_solution G.number_field_abs_value_condition_3 G.submodule_independence_1 G.finite_submodule_data G.number_field_extension_condition_157 mul_idempotent_both
  have ex := scheme_property_of_subfield G.scheme_absolute_value_data G.place
  obtain ⟨c₁, t₁, lo⟩ := lo
  obtain ⟨c₂, t₂, fl⟩ := exists_uniform_galois_plane_bound G (scheme_criterion G.has_100 G.scheme_absolute_value_data G.place_condition_1 G.field_algebra_condition_17 mul_idempotent_both) gb pi
  obtain ⟨r₀, t₀, e₀⟩ : ∃ r₀ : ℕ × ℕ → ℕ, SublatticeShiftAndTailConditions r₀ ∧ ∀ w g, r₀ (w, g) = if w = 1 then g else dim g w :=
    ⟨fun p => if p.1 = 1 then p.2 else dim p.2 p.1, SublatticeShiftAndTailConditions.hei_100 (g := fun p => p.2 + dim p.2 p.1)
      (by unfold dim; fun_prop) fun p => by split_ifs <;> omega, fun _ _ => rfl⟩
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1), p.2.2.2.2))
    (c₂ (p.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1))), by fun_prop, fun N₀ N w g ε hε hN hw hg => ?_⟩
  obtain ⟨A, e₁, hA⟩ := lo N₀ N w (if w = 1 then g else dim g w) ε hε hN hw
  obtain ⟨A', e₂, hA'⟩ := fl N₀ N w
    (if w = 1 then g else dim g w) hN hw
  refine ⟨max A A', by rw [e₁, e₂, ← e₀], fun F K _ _ _ _ _ _ C j hj n P X s b V hgen log_height_rat_cast_le_1 hP hV => ?_⟩
  clear e₁ e₂
  have hr : finrank base_field (X.R w 0) = if w = 1 then g else dim g w := by
    subst hgen
    split_ifs with h
    exacts [(sp.dim base_field K X w hg).2.1 h, (sp.dim base_field K X w hg).2.2 (by omega)]
  have mul : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F :=
    fun E _ _ _ => by exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  refine ⟨fun E _ _ _ C' p hp => ?_, fun h hh => ?_⟩
  · have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ : E →ₐ[F] base_field := IsAlgClosed.lift
    let _ : Algebra E base_field := φ.toRingHom.toAlgebra
    obtain ⟨j', hj', h_loc_14826⟩ := ex F K C j hj n P log_height_rat_cast_le_1 E C' p (fun a => φ.commutes a) hp
    have hF : ∀ y, P.cartier_image_condition F y → y ∈ Set.range j' := fun y hy => (h_loc_14826 y).1 fun γ _ => hy γ fun a => γ.commutes a
    refine (tendsto_coeff_sum_smul E K C' j' hj' X w _ (hF _ hP.rat) hw).2 fun r f γ γ' hf =>
      (hA' F K n P X s b V hP hr hV E C' j' hj' hF r f γ γ' hf).trans ?_
    rw [← mul_assoc, ← mul E]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right A A']) (Nat.cast_nonneg _)
  obtain ⟨r, f, Z, hf, hlo_136, hV⟩ := hV
  obtain rfl : r = if w = 1 then g else dim g w := by rw [← hr, ← hlo_136, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hP hf hlo_136
  obtain ⟨E, _, _, _, hFE, h_loc_11651⟩ := (G.place.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := G.place.ext E
  obtain ⟨γ, γ', h_arg_12458, hei_109⟩ := hZ' E hFE (fun a ha => h_loc_11651 a (by simp [ha])) T
  let _ : Algebra F E := (core_hypothesis_holds_4.exists_map_of_aeval_eq_zero_iff hFE).toAlgebra
  obtain ⟨⟨C', p, hp⟩, -⟩ := G.change F E C
  obtain ⟨j', hj', h_loc_14826⟩ := ex F K C j hj n P log_height_rat_cast_le_1 E C' p (core_hypothesis_holds_4.map_initial_term hFE) hp
  rw [show {y | P.cartier_image_condition E y} = Set.range j' from Set.ext h_loc_14826] at h_arg_12458
  have hle := (tendsto_coeff_sum_smul E K C' j' hj' X w _ ((h_loc_14826 _).1 fun γ _ => hP.rat γ fun a => γ.commutes a) hw).1 (hh E C' p hp)
    _ f γ γ' h_arg_12458
  have hm := mul_le_mul_of_nonneg_left (le_max_left A A') (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [hV E T fun a ha => h_loc_11651 a (by simp [ha])] at hei_109
  rw [mul E] at hei_109 hm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < finrank F E by exact_mod_cast Module.finrank_pos)
  linarith

end w_arith.ValuedFieldExtensions_5.wit_100.PrimeDegreeBounds

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.ConePolynomialSystem

theorem dedekind_integrality_condition_holds : dedekind_integrality_condition_2 := wit_100.PrimeDegreeBounds.finite_bound_of_radial_contraction

end w_arith.EffectiveForm_1
