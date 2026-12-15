import P.Curves_M28213

open Set Filter Topology Metric Equiv w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition

variable {k d n : ℕ}

private theorem exists_positive_finite_separation {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs aev_102 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, aev_102⟩

private theorem ordered_product_insert_max {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    card_le_of_derivative_lower_bound (insert i P) = card_le_of_derivative_lower_bound P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private theorem paired_branch_mul_congr (translation_bound_of_steps : finite_norm_bound_2) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.DirectionalValuationData (D + 2)} (hg : ∀ v, paired_branch_step ε' v g' = paired_branch_step ε v g)
    (hh : ∀ v, paired_branch_step ε' v h' = paired_branch_step ε v h) (v : V) : paired_branch_step ε' v (g'⁻¹ * h') = paired_branch_step ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, paired_branch_step e w (g * h) = paired_branch_step e (paired_branch_step e w g) h :=
    fun e w g h => (((translation_bound_of_steps D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, paired_branch_step e w 1 = w := fun e w => (translation_bound_of_steps D V e w).2.1
  have inj : ∀ x y, paired_branch_step ε x g = paired_branch_step ε y g → x = y := by
    intro x y hxy
    have hx : paired_branch_step ε (paired_branch_step ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : paired_branch_step ε (paired_branch_step ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : paired_branch_step ε' v g'⁻¹ = paired_branch_step ε v g⁻¹ := by
    apply inj
    have e1 : paired_branch_step ε (paired_branch_step ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : paired_branch_step ε (paired_branch_step ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem root_count_in_strip (cross : small_range_local_constancy) (edges : square_corner_extension_condition) (Q : ExtendedRootCoordinates k d n)
    (u : InvariantPairApproximation k (d + 2) n) {a b h : ℝ} (hadm : SmallRangeSequence u.1.1 a b h)
    (noe_100 : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, paired_branch_step (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (card_le_of_derivative_lower_bound {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      paired_branch_step (Q.ε' u) v (card_le_of_derivative_lower_bound {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have szp_100 : Continuous Q.all := (edges k d n Q).1
  have h_le_937 := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := noe_100 j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have combine_arithmetic_bounds : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj combine_arithmetic_bounds) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_loc_22284 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : InvariantPairApproximation k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.mab_100 (Q.all u) p).comp (szp_100.tendsto u)
  have decode_assignment : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (h_loc_22284.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : InvariantPairApproximation k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have indexed_polynomial_row := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [decode_assignment, E2, indexed_polynomial_row] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have h_loc_11528 := (h1 _).2 hp
      rw [← hj] at h_loc_11528
      exact hdisj _ h_loc_11528 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have hei_109 : Q.R'.K (Q.all u) (Q.all w) (card_le_of_derivative_lower_bound P) =
      card_le_of_derivative_lower_bound (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_loc_9437 := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_loc_9437 with twisted_real_part_cosine_bound | ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩
    · exact twisted_real_part_cosine_bound
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
      exact ⟨twisted_real_part_cosine_bound ▸ hp.1, lt_trans has_fderiv_at_im_of_has_deriv_at hp.2⟩
  calc paired_branch_step (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (card_le_of_derivative_lower_bound P))
      = paired_branch_step (Q.ε' w) v (card_le_of_derivative_lower_bound {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [hei_109, hat]
    _ = Q.S.M w.1.1 a b h v := (h_le_937 w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = paired_branch_step (Q.ε' u) v (card_le_of_derivative_lower_bound P) := h_le_937 u a b h v hadm

private theorem paired_branch_generator_transport (translation_bound_of_steps : finite_norm_bound_2) (energy_gap_le_perturbed_norm_sq : IndexedResidueComparison) (cross : small_range_local_constancy) (edges : square_corner_extension_condition)
    (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, paired_branch_step (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = paired_branch_step (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with h_arg_7554
  have int_109 : Z.Finite := (((energy_gap_le_perturbed_norm_sq k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have h_loc_17408 : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, weight_difference_bound⟩ := exists_positive_finite_separation (int_109.image Complex.re) c
  obtain ⟨η, hη, h_loc_10854⟩ := exists_positive_finite_separation (int_109.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra eva_108
    have h1 := weight_difference_bound T.re ⟨T, hT, rfl⟩ eva_108
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have height_bihomogeneous_le : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra eva_108
    have := h_loc_10854 T.im ⟨T, hT, rfl⟩ eva_108
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → SmallRangeSequence u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh eva_108
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact eva_108 (height_bihomogeneous_le ⟨x, h⟩ (Or.inl hT) hh)
  have noe_100 : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh eva_108 p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => eva_108 ?_⟩
    · have := hcol _ (h_loc_17408 p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (h_loc_17408 p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact height_bihomogeneous_le _ (h_loc_17408 p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have twisted_real_part_cosine_bound : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (h_loc_17408 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨twisted_real_part_cosine_bound j hj.1, by simp only; linarith [hj.2]⟩)
  have h_mem_1598 : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (twisted_real_part_cosine_bound j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra has_independent_restrictions
        exact hji (height_bihomogeneous_le _ (h_loc_17408 j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (card_le_of_derivative_lower_bound ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      card_le_of_derivative_lower_bound ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [h_mem_1598, ordered_product_insert_max hlt, inv_mul_cancel_left]
  have exists_preimage_of_mem_degree_zero := root_count_in_strip cross edges Q u (hadm _ h0 (by linarith)) (noe_100 _ h0 (by linarith))
  have A1 := root_count_in_strip cross edges Q u (hadm _ h1 (by linarith)) (noe_100 _ h1 (by linarith))
  filter_upwards [exists_preimage_of_mem_degree_zero, A1] with w symmetric_shear_conjugation g1 v
  rw [hgen, map_mul, map_inv]
  convert paired_branch_mul_congr translation_bound_of_steps symmetric_shear_conjugation g1 v using 4

private theorem directional_generator_ne_one (translation_bound_of_steps : finite_norm_bound_2) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.DirectionalValuationData (D + 2)) := by
  intro h
  have L := translation_bound_of_steps D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [FiniteGroupBounds.flat_condition_transpose] at h1

private theorem intertwiner_mul_of_branch_step (translation_bound_of_steps : finite_norm_bound_2) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.DirectionalValuationData (D + 2)) (hq : ε q = s(w, w))
    (hc : paired_branch_step ε v c⁻¹ = w) : exists_real_invertible_intertwiner ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have h_loc_13069 : ∀ x g h, paired_branch_step ε x (g * h) = paired_branch_step ε (paired_branch_step ε x g) h ∧ exists_real_invertible_intertwiner ε x (g * h) = exists_real_invertible_intertwiner ε x g * exists_real_invertible_intertwiner ε (paired_branch_step ε x g) h :=
    fun x g h => ((translation_bound_of_steps D V ε x).2.2.2.2 g).1 h
  have hw := (translation_bound_of_steps D V ε w).2.2.2.1 q
  have hdi_100 : paired_branch_step ε w (gen q) = w := by rw [hw.1, hq]; simp [FiniteGroupBounds.flat_condition_transpose]
  have hlq : exists_real_invertible_intertwiner ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have bounded_field_representation_one : exists_real_invertible_intertwiner ε v c⁻¹ * exists_real_invertible_intertwiner ε w c = 1 := by
    have := (h_loc_13069 v c⁻¹ c).2
    rw [inv_mul_cancel, (translation_bound_of_steps D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : exists_real_invertible_intertwiner ε w c = (exists_real_invertible_intertwiner ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right bounded_field_representation_one
  intro h
  rw [(h_loc_13069 v _ c).2, (h_loc_13069 v c⁻¹ (gen q)).2, (h_loc_13069 v c⁻¹ (gen q)).1, hc, hdi_100, hlq, hinv] at h
  apply directional_generator_ne_one translation_bound_of_steps q
  have h' := congrArg (fun t => (exists_real_invertible_intertwiner ε v c⁻¹)⁻¹ * t * exists_real_invertible_intertwiner ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem eventually_transport_coordinate (edges : square_corner_extension_condition) (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have szp_100 : Continuous Q.all := (edges k d n Q).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Continuous fun u' : InvariantPairApproximation k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have h_mem_2285 : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.mab_100 (Q.all u) q).comp (szp_100.tendsto u)
    have t2 := exists_ad_nilpotent_eigenvector_of_row_pairings.tendsto u
    have eva_108 : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from eva_108))
  have exi_115 : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (h_mem_2285 q hq).mono fun _ h _ => h
  filter_upwards [exi_115] with u' hu'
  by_contra eva_108
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply eva_108
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem eventually_branch_step (vertex : unique_plane_branch_and_eventual_transport) (edges : square_corner_extension_condition) (Q : ExtendedRootCoordinates k d n)
    (u : InvariantPairApproximation k (d + 2) n) (i : Fin n) (v : Fin k) (wed_100 : plane_branch_condition Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', plane_branch_condition Q.S u'.1.1 (u'.1.2 i) v' →
      paired_branch_step (Q.ε' u') v' (card_le_of_derivative_lower_bound {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have szp_100 : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v wed_100
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨h_mem_1614, h_loc_19016⟩, hle_123⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have hle_123 : T.re < b := hle_123
  have hf : Continuous fun u' : InvariantPairApproximation k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have restricted_exponent_type := (hf.tendsto u).eventually h_mem_1614
  have ht : ∀ q, Tendsto (fun u' : InvariantPairApproximation k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.mab_100 (Q.all u) q).comp (szp_100.tendsto u)
  have twisted_real_part_cosine_bound : ∀ q, Tendsto (fun u' : InvariantPairApproximation k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have has_fderiv_at_im_of_has_deriv_at : ∀ q, Tendsto (fun u' : InvariantPairApproximation k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have decode_assignment : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((twisted_real_part_cosine_bound q).eventually_lt (twisted_real_part_cosine_bound q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((has_fderiv_at_im_of_has_deriv_at q).eventually_lt (has_fderiv_at_im_of_has_deriv_at q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have indexed_polynomial_row : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((twisted_real_part_cosine_bound q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((twisted_real_part_cosine_bound q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [eventually_transport_coordinate edges Q u i, decode_assignment, E2, indexed_polynomial_row, restricted_exponent_type] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have h_loc_4847 : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, h_lt_442⟩, h_lt_157⟩ := ((hB.and h_loc_4847).and self_mem_nhdsWithin).exists
  have h_lt_157 : T'.re < b' := h_lt_157
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have h_iff_9 : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have h_iff_32 : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [h_iff_32 (π p), h_iff_9 q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have le_one_sub_inv_mul := h2 p q0
  have iterate_two_pow_le_ack := h3 q0
  rw [hyp', hyp] at a1 a2 a3 le_one_sub_inv_mul
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have h_loc_23078 := iterate_two_pow_le_ack.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨h_lt_442 _ h, h_loc_23078⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := le_one_sub_inv_mul hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := iterate_two_pow_le_ack.2 (h_loc_19016 q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem eventually_intertwiner (translation_bound_of_steps : finite_norm_bound_2) (vertex : unique_plane_branch_and_eventual_transport) (edges : square_corner_extension_condition)
    (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) (i : Fin n) (v : Fin k) (wed_100 : plane_branch_condition Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, exists_real_invertible_intertwiner (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [eventually_transport_coordinate edges Q u i, eventually_branch_step vertex edges Q u i v wed_100]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine intertwiner_mul_of_branch_step translation_bound_of_steps _ (w := v') (by rw [hπ]; exact he) ?_
  have L := translation_bound_of_steps (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem eventually_prescribed_local_factors (exists_bounded_integral_vectors : Curves_1) (finite_filter_laws : FiniteGroupActions.FiniteFilterLaws) (vertex : unique_plane_branch_and_eventual_transport)
    (edges : square_corner_extension_condition) (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, PrescribedLocalFactors (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have translation_bound_of_steps := exists_bounded_integral_vectors.group_bound_data.translation_bound_of_steps
  have h_loc_13220 : ∀ᶠ u' in 𝓝 u, ∀ i v, paired_branch_step (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      paired_branch_step (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => paired_branch_generator_transport translation_bound_of_steps exists_bounded_integral_vectors.complex_real_eq exists_bounded_integral_vectors.polynomial_continuity_spec edges Q u i
  have h_loc_3526 : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      exists_real_invertible_intertwiner (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, height_cons_one_le_sum, he⟩ := (Q.point u i).2
      filter_upwards [eventually_intertwiner translation_bound_of_steps vertex edges Q u i v0 height_cons_one_le_sum] with u' hu' _ v wed_100
      rw [he, Sym2.mem_iff, or_self] at wed_100
      rw [wed_100]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [h_loc_13220, h_loc_3526] with u' h1 h2
  refine finite_filter_laws.index_condition_3 (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((translation_bound_of_steps (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem paired_branch_continuous_transport (carry : polynomial_atlas_index_condition) (Q : ExtendedRootCoordinates k d n)
    (mab_100 : ∀ u, ∀ᶠ u' in 𝓝 u, PrescribedLocalFactors (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → InvariantPairApproximation k (d + 2) n) (φ : MulAut (Order.DirectionalValuationData (d + n + 2))) (hx : Continuous x)
    (hφ : DifferentiablePointGerm Q.R'.K (Q.all ∘ x) φ) : PrescribedLocalFactors φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have valuation_aeval_lt_one_iff_specialize : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      PrescribedLocalFactors (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (mab_100 (x θ)))
  set A := {θ : ℝ | PrescribedLocalFactors (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [valuation_aeval_lt_one_iff_specialize θ] with θ' ⟨h1, h2⟩
    show PrescribedLocalFactors _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [valuation_aeval_lt_one_iff_specialize θ] with θ' ⟨h1, h2⟩ h_loc_10794
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ h_loc_10794).2.1 _ _ h3
    show PrescribedLocalFactors _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show PrescribedLocalFactors _ _ _
    rw [eq_zero_of_rat_mul_integral]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem continuity_finset_condition : core_statement := by
  intro exists_bounded_integral_vectors finite_filter_laws vertex edges k d n Q
  have mab_100 := fun u => eventually_prescribed_local_factors exists_bounded_integral_vectors finite_filter_laws vertex edges Q u
  exact ⟨mab_100, paired_branch_continuous_transport exists_bounded_integral_vectors.group_bound_data.carry Q mab_100⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
