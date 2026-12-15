import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

private theorem exists_positive_finite_separation {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs aev_102 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, aev_102⟩

private theorem ordered_product_insert_max {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    card_le_of_derivative_lower_bound (insert i P) = card_le_of_derivative_lower_bound P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem paired_branch_mul_congr (translation_bound_of_steps : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.DirectionalValuationData (d + 2)} (hg : ∀ v, paired_branch_step ε' v g' = paired_branch_step ε v g)
    (hh : ∀ v, paired_branch_step ε' v h' = paired_branch_step ε v h) (v : V) : paired_branch_step ε' v (g'⁻¹ * h') = paired_branch_step ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, paired_branch_step e w (g * h) = paired_branch_step e (paired_branch_step e w g) h :=
    fun e w g h => (((translation_bound_of_steps d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, paired_branch_step e w 1 = w := fun e w => (translation_bound_of_steps d V e w).2.1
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

private theorem root_count_in_strip (cross : small_range_local_constancy) {k d : ℕ} (Q : NormalLevelSubgroup k (d + 2))
    (u : Num_100 k (d + 2)) {a b h : ℝ} (hadm : SmallRangeSequence u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, paired_branch_step (Q.ε u') v (Q.R.K u.exists_integral_polynomial_simple_root u'.exists_integral_polynomial_simple_root
      (card_le_of_derivative_lower_bound (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with height_bound_scaled_monomial
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have h_loc_2396 : ∀ (w : Num_100 k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.exists_integral_polynomial_simple_root j ∈ box := by
    intro w j
    simp [OrderedRootData.at]
  have h_loc_9509 : ∀ j, ¬(u.1.F (Q.R.y u.exists_integral_polynomial_simple_root j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.exists_integral_polynomial_simple_root j ∉ box → Q.R.y u.exists_integral_polynomial_simple_root j ∈ out := by
    intro j hj
    set T := Q.R.y u.exists_integral_polynomial_simple_root j with hT
    have h_le_4924 : T.re ≠ a := by
      intro he
      apply h_loc_9509 j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have hle_123 : T.re ≠ b := by
      intro he
      apply h_loc_9509 j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [height_bound_scaled_monomial, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have combine_arithmetic_bounds : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h_le_4924),
      lt_of_le_of_ne (not_lt.1 h2) hle_123⟩
    have h_loc_2794 : T.im ≠ h := by
      intro he
      apply h_loc_9509 j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨combine_arithmetic_bounds.1.le, combine_arithmetic_bounds.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj combine_arithmetic_bounds) (Ne.symm h_loc_2794))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [height_bound_scaled_monomial, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_loc_22284 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have h_loc_14836 : Continuous fun w : Num_100 k (d + 2) => w.exists_integral_polynomial_simple_root :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : Num_100 k (d + 2) => Q.R.y w.exists_integral_polynomial_simple_root (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root p)) (𝓝 u)
      (𝓝 (Q.R.y u.exists_integral_polynomial_simple_root p)) := fun p => (Q.R.mab_100 u.exists_integral_polynomial_simple_root p).comp (h_loc_14836.tendsto u)
  have decode_assignment : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.exists_integral_polynomial_simple_root p ∈ box → Q.R.y w.exists_integral_polynomial_simple_root (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root p) ∈ box) ∧
      (Q.R.y u.exists_integral_polynomial_simple_root p ∈ out → Q.R.y w.exists_integral_polynomial_simple_root (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.exists_integral_polynomial_simple_root p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.exists_integral_polynomial_simple_root p ∈ out
      · exact ((ht p).eventually_mem (h_loc_22284.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.exists_integral_polynomial_simple_root q).re < (Q.R.y u.exists_integral_polynomial_simple_root p).re →
      (Q.R.y w.exists_integral_polynomial_simple_root (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root q)).re < (Q.R.y w.exists_integral_polynomial_simple_root (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.exists_integral_polynomial_simple_root q).re < (Q.R.y u.exists_integral_polynomial_simple_root p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have indexed_polynomial_row := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [decode_assignment, E2, indexed_polynomial_row] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root).toEmbedding := by
    ext j
    rw [h_loc_2396, Finset.mem_map_equiv, hP, h_loc_2396]
    have hj : j = Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root ((Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have h_loc_11528 := (h1 _).2 (hoff _ hp)
      rw [← hj] at h_loc_11528
      exact hdisj _ h_loc_11528 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have hei_109 : Q.R.K u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root (card_le_of_derivative_lower_bound P) =
      card_le_of_derivative_lower_bound (P.map (Q.R.π u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.exists_integral_polynomial_simple_root).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_loc_9437 := (Q.R.sorted u.exists_integral_polynomial_simple_root).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_loc_9437 with twisted_real_part_cosine_bound | ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩
    · exact twisted_real_part_cosine_bound
    · exfalso
      apply hq
      rw [hP, h_loc_2396] at hp ⊢
      simp only [height_bound_scaled_monomial, mem_ofPred_eq] at hp ⊢
      simp only at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
      exact ⟨twisted_real_part_cosine_bound ▸ hp.1, lt_trans has_fderiv_at_im_of_has_deriv_at hp.2⟩
  calc paired_branch_step (Q.ε w) v (Q.R.K u.exists_integral_polynomial_simple_root w.exists_integral_polynomial_simple_root (card_le_of_derivative_lower_bound P))
      = paired_branch_step (Q.ε w) v (card_le_of_derivative_lower_bound (Q.R.at w box)) := by rw [hei_109, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound P) := (Q.edges u).2.2 a b h v hadm

private theorem paired_branch_generator_transport (path : CarryLiftHypotheses) (energy_gap_le_perturbed_norm_sq : IndexedResidueComparison) (cross : small_range_local_constancy)
    {k d : ℕ} (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, paired_branch_step (Q.ε u') v (Q.R.K u.exists_integral_polynomial_simple_root u'.exists_integral_polynomial_simple_root (gen i)) = paired_branch_step (Q.ε u) v (gen i) := by
  have int_109 : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((energy_gap_le_perturbed_norm_sq k (d + 2) Q.pos).2.2 u.1).2.1
  have h_loc_17408 : ∀ j, ¬(u.1.F (Q.R.y u.exists_integral_polynomial_simple_root j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.exists_integral_polynomial_simple_root) := fun j j' e =>
    (Q.R.sorted u.exists_integral_polynomial_simple_root).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.exists_integral_polynomial_simple_root j ∈ O := by
    intro O j
    simp [OrderedRootData.at]
  set c := (Q.R.y u.exists_integral_polynomial_simple_root i).re with hc
  set e := (Q.R.y u.exists_integral_polynomial_simple_root i).im with he
  obtain ⟨δ, hδ, weight_difference_bound⟩ := exists_positive_finite_separation (int_109.image Complex.re) c
  obtain ⟨η, hη, h_loc_10854⟩ := exists_positive_finite_separation (int_109.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra eva_108
    have h1 := weight_difference_bound T.re ⟨T, hT, rfl⟩ eva_108
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → SmallRangeSequence u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh eva_108
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := h_loc_10854 h ⟨⟨x, h⟩, hT, rfl⟩ eva_108
      linarith
  have exists_preimage_of_mem_degree_zero := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have twisted_real_part_cosine_bound : ∀ j, (Q.R.y u.exists_integral_polynomial_simple_root j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.exists_integral_polynomial_simple_root j).re = c :=
    fun j hj => hcol _ (h_loc_17408 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.exists_integral_polynomial_simple_root).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨twisted_real_part_cosine_bound j hj.1, by simp only; linarith [hj.2]⟩)
  have h_mem_1598 : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.exists_integral_polynomial_simple_root j).im = e
      · exact Or.inl (hinj (Complex.ext (twisted_real_part_cosine_bound j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra has_independent_restrictions
        have h1 := h_loc_10854 _ ⟨_, h_loc_17408 j, rfl⟩ hji
        have h2 : |(Q.R.y u.exists_integral_polynomial_simple_root j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (card_le_of_derivative_lower_bound (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      card_le_of_derivative_lower_bound (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [h_mem_1598, ordered_product_insert_max hlt, inv_mul_cancel_left]
  filter_upwards [root_count_in_strip cross Q u exists_preimage_of_mem_degree_zero, root_count_in_strip cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact paired_branch_mul_congr path.translation_bound_of_steps h0 h1 v

private theorem eventually_prescribed_local_factors (path : CarryLiftHypotheses) (energy_gap_le_perturbed_norm_sq : IndexedResidueComparison) (cross : small_range_local_constancy)
    {k d : ℕ} (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, PrescribedLocalFactors (Q.R.K u.exists_integral_polynomial_simple_root u'.exists_integral_polynomial_simple_root) (Q.ε u) (Q.ε u') := by
  have szp_100 : ∀ᶠ u' in 𝓝 u, ∀ i v, paired_branch_step (Q.ε u') v (Q.R.K u.exists_integral_polynomial_simple_root u'.exists_integral_polynomial_simple_root (gen i)) =
      paired_branch_step (Q.ε u) v (gen i) := eventually_all.2 fun i => paired_branch_generator_transport path energy_gap_le_perturbed_norm_sq cross Q u i
  filter_upwards [szp_100] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.translation_bound_of_steps d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem paired_branch_continuous_transport (carry : polynomial_atlas_index_condition) {k d : ℕ} (Q : NormalLevelSubgroup k (d + 2))
    (mab_100 : ∀ u, ∀ᶠ u' in 𝓝 u, PrescribedLocalFactors (Q.R.K u.exists_integral_polynomial_simple_root u'.exists_integral_polynomial_simple_root) (Q.ε u) (Q.ε u'))
    (x : ℝ → Num_100 k (d + 2)) (φ : MulAut (Order.DirectionalValuationData (d + 2))) (hx : Continuous x)
    (hφ : DifferentiablePointGerm Q.R.K (fun θ => (x θ).exists_integral_polynomial_simple_root) φ) : PrescribedLocalFactors φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral, hf2⟩ := hφ
  have L := carry d (Fin k)
  have valuation_aeval_lt_one_iff_specialize : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).exists_integral_polynomial_simple_root (x θ').exists_integral_polynomial_simple_root * f θ ∧
      PrescribedLocalFactors (Q.R.K (x θ).exists_integral_polynomial_simple_root (x θ').exists_integral_polynomial_simple_root) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (mab_100 (x θ)))
  set A := {θ : ℝ | PrescribedLocalFactors (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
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

theorem finite_family_continuity : comparison_estimate := by
  intro path energy_gap_le_perturbed_norm_sq cross k d Q
  exact ⟨eventually_prescribed_local_factors path energy_gap_le_perturbed_norm_sq cross Q,
    paired_branch_continuous_transport path.carry Q (eventually_prescribed_local_factors path energy_gap_le_perturbed_norm_sq cross Q)⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
