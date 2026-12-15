import P.Curves_M28213
import P.PlanePolynomialMonicAndDegree_M92295

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition.ContinuousPolynomialMap
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace Complex

variable {k d n : ℕ}

private lemma monic_eq_prod_linear_of_splits {m : ℕ} {p : ℂ[X]} (h_monic_17 : p.Monic) (exists_weighted_homogeneous_monic_relation : p.natDegree = m) :
    ∃ y : Fin m → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = m := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, exists_weighted_homogeneous_monic_relation]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_17
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : m = _)]
  simp [List.getElem_map]

theorem exists_minimal_prime_separators {P : ℂ → Prop} (hP : {z | P z}.Finite) :
    ∃ ρ > 0, ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z' := by
  have hE : {q : ℂ × ℂ | P q.1 ∧ P q.2 ∧ q.1 ≠ q.2}.Finite :=
    (hP.prod hP).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have exi_115 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q ∈ {q : ℂ × ℂ | P q.1 ∧ P q.2 ∧ q.1 ≠ q.2},
      3 * ρ ≤ dist q.1 q.2 := by
    refine (Filter.eventually_all_finite hE).2 fun q hq => ?_
    have hpos : 0 < dist q.1 q.2 / 3 := by
      have := dist_pos.2 hq.2.2
      positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ
    linarith [hρ.2]
  obtain ⟨ρ, hρ, h_lt_505⟩ := (exi_115.and self_mem_nhdsWithin).exists
  exact ⟨ρ, h_lt_505, fun z z' hz hz' eva_108 => hρ (z, z') ⟨hz, hz', eva_108⟩⟩

private lemma preconnected_near_discrete_set {X : Type*} [TopologicalSpace X] {P : ℂ → Prop} {ρ : ℝ}
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z') {s : Set X} (hs : IsPreconnected s)
    {γ : X → ℂ} (hγ : ContinuousOn γ s) (h_loc_19040 : ∀ x ∈ s, ∃ z, P z ∧ dist (γ x) z < ρ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {z : ℂ} (hz : P z) (h : dist (γ x) z < ρ) :
    dist (γ y) z < ρ := by
  set V : Set ℂ := ⋃ z' ∈ {z' | P z' ∧ z' ≠ z}, ball z' ρ with h_arg_13208
  have hV : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hUV : Disjoint (ball z ρ) V := by
    rw [Set.disjoint_left]
    intro Y h_loc_304 h_loc_6219
    rw [h_arg_13208, mem_iUnion₂] at h_loc_6219
    obtain ⟨z', ⟨hz', eva_108⟩, hY'⟩ := h_loc_6219
    have h1 := hsep z' z hz' hz eva_108
    have h2 : dist z' z ≤ dist Y z' + dist Y z := dist_triangle_left z' z Y
    rw [mem_ball] at h_loc_304 hY'
    linarith [dist_nonneg (x := Y) (y := z)]
  have hcover : γ '' s ⊆ ball z ρ ∪ V := by
    rintro _ ⟨x', hx', rfl⟩
    obtain ⟨z', hz', hd⟩ := h_loc_19040 x' hx'
    by_cases he : z' = z
    · exact Or.inl (mem_ball.2 (he ▸ hd))
    · exact Or.inr (mem_biUnion (x := z') ⟨hz', he⟩ (mem_ball.2 hd))
  rcases (hs.image γ hγ).subset_or_subset isOpen_ball hV hUV hcover with hsub | hsub
  · exact mem_ball.1 (hsub ⟨y, hy, rfl⟩)
  · exact absurd (hsub ⟨x, hx, rfl⟩) (Set.disjoint_left.1 hUV (mem_ball.2 h))

theorem eventually_roots_near_special_fiber (h_mem_710 : analytic_differentiation_condition) (hk : 0 < k) (p₀ : GaloisEquivariantPlaneData k d) (β₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ w : GaloisEquivariantPlaneData k d × ℂ in 𝓝 (p₀, β₀), ∀ Y, (w.1.F w.2).IsRoot Y →
      ∃ z, (p₀.F β₀).IsRoot z ∧ dist Y z < ρ := by
  set cf : GaloisEquivariantPlaneData k d × ℂ → Fin k → ℂ := fun w i => (w.1.F w.2).coeff i with hcf
  have hF : ∀ w : GaloisEquivariantPlaneData k d × ℂ, w.1.F w.2 = monic_of_monic_specializations (cf w) := by
    intro w
    obtain ⟨hm, hd⟩ := PolynomialSubmodule_2.plane_polynomial_monic_and_degree hk w.1 w.2
    conv_lhs => rw [hm.as_sum, hd]
    simp only [monic_of_monic_specializations, hcf]
    rw [Fin.sum_univ_eq_sum_range (fun i => C ((w.1.F w.2).coeff i) * X ^ i)]
  have hcont : Continuous cf := by
    refine continuous_pi fun i => ?_
    simp only [hcf, GaloisEquivariantPlaneData.F, coeff_add, coeff_sub, coeff_X_pow, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    refine (continuous_const.sub (Continuous.if_const _ (by fun_prop) continuous_const)).add
      (continuous_finsetSum _ fun p _ => Continuous.if_const _ (by fun_prop) continuous_const)
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation, -, -, h_loc_19040⟩ := h_mem_710 k (cf (p₀, β₀))
  obtain ⟨y, hy⟩ := monic_eq_prod_linear_of_splits h_monic_17 exists_weighted_homogeneous_monic_relation
  filter_upwards [(hcont.tendsto (p₀, β₀)).eventually (h_loc_19040 y hy ρ hρ)] with w ⟨y', hy', hdist⟩ Y hY
  rw [hF w, hy', IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hY
  obtain ⟨j, -, hj⟩ := hY
  have h_le_5129 : Y = y' j := by simpa [sub_eq_zero] using hj
  refine ⟨y j, ?_, ?_⟩
  · have h0 := hF (p₀, β₀)
    simp only at h0
    rw [h0, hy, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨j, Finset.mem_univ _, by simp⟩
  · rw [h_le_5129, dist_eq_norm]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hdist

private lemma rectangle_mem_ball {β₀ : ℂ} {r x h : ℝ} (hr : 0 < r) (hx : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2))
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) : (⟨x, h⟩ : ℂ) ∈ ball β₀ r := by
  rw [mem_ball, Complex.dist_eq]
  have h2 : ‖(⟨x, h⟩ : ℂ) - β₀‖ ^ 2 < r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2),
      mul_nonneg (sub_nonneg.2 hh.1) (sub_nonneg.2 hh.2)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 h2

private lemma not_mem_ball_of_re_gap {β₀ T : ℂ} {r : ℝ} (hr : 0 < r) (h : r / 2 ≤ |T.re - β₀.re|) :
    T ∉ ball β₀ (r / 4) := by
  rw [mem_ball, Complex.dist_eq, not_lt]
  calc r / 4 ≤ |T.re - β₀.re| := by linarith
    _ = |(T - β₀).re| := by rw [Complex.sub_re]
    _ ≤ ‖T - β₀‖ := Complex.abs_re_le_norm _

private lemma not_mem_ball_of_im_gap {β₀ T : ℂ} {r : ℝ} (hr : 0 < r) (h : r / 2 ≤ |T.im - β₀.im|) :
    T ∉ ball β₀ (r / 4) := by
  rw [mem_ball, Complex.dist_eq, not_lt]
  calc r / 4 ≤ |T.im - β₀.im| := by linarith
    _ = |(T - β₀).im| := by rw [Complex.sub_im]
    _ ≤ ‖T - β₀‖ := Complex.abs_im_le_norm _

private lemma branch_value_is_root (S : Frame k d) (w : GaloisEquivariantPlaneData k d) {x : ℝ} (hxl : ∀ τ, EquivariantDomainMap w x τ) (τ : ℝ)
    (j : Fin k) : (w.F ⟨x, τ⟩).IsRoot (S.Y j (w, x, τ)) := by
  have hy := (S.line w x τ hxl).1.mapsTo (mem_univ j)
  have := (Polynomial.mem_rootSet.mp hy).2
  simpa [Polynomial.aeval_def, Polynomial.IsRoot] using this

private lemma preconnected_local_choice {X : Type*} [TopologicalSpace X] {P : ℂ → Prop} {ρ : ℝ}
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z') {s : Set X} (hs : IsPreconnected s)
    {γ : X → ℂ} (hγ : ContinuousOn γ s) (h_loc_19040 : ∀ x ∈ s, ∃ z, P z ∧ dist (γ x) z < ρ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {z : ℂ} (hz : P z) : dist (γ x) z < ρ ↔ dist (γ y) z < ρ :=
  ⟨preconnected_near_discrete_set hsep hs hγ h_loc_19040 hx hy hz, preconnected_near_discrete_set hsep hs hγ h_loc_19040 hy hx hz⟩

theorem eventually_regular_outside_branch_ball (hP : IndexedResidueComparison) (hk : 0 < k) {p₀ : GaloisEquivariantPlaneData k d} {L : ℕ} {a : ℕ → ℝ}
    {β : ℕ → ℂ} (h_loc_11894 : ValuedChartConditions p₀ L a β) (t : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 p₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ∉ ball (β t) r → (w.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hP k d hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -, -⟩ := hu p₀
  set K : Set ℂ := closedBall 0 ρ ∩ ({T : ℂ | T.re ∈ Icc (a t) (a (t + 1))} ∩ (ball (β t) r)ᶜ) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 ρ).inter_right ((isClosed_Icc.preimage Complex.continuous_re).inter
      isOpen_ball.isClosed_compl)
  have hsep : ∀ T ∈ K, (p₀.F T).Separable := by
    rintro T ⟨-, hT, hle_123⟩
    by_contra hns
    obtain ⟨s, hs, rfl⟩ := h_loc_11894.2.2 T (Or.inl hns)
    have twisted_real_part_cosine_bound := h_loc_11894.2.1 s hs
    have hst : s = t := by
      rcases lt_trichotomy s t with h | h | h
      · have : a (s + 1) ≤ a t := h_loc_11894.1.monotone h
        linarith [twisted_real_part_cosine_bound.2, hT.1]
      · exact h
      · have : a (t + 1) ≤ a s := h_loc_11894.1.monotone h
        linarith [twisted_real_part_cosine_bound.1, hT.2]
    subst hst
    exact hle_123 (mem_ball_self hr)
  have h_mem_1133 : ∀ᶠ w in 𝓝 p₀, ∀ T ∈ K, (w.F T).Separable :=
    hKc.eventually_forall_of_forall_eventually fun T hT => hopen.mem_nhds (hsep T hT)
  filter_upwards [h_mem_1133, hρ] with w h1 h2 T hT hle_123
  by_cases hn : ρ < ‖T‖
  · exact h2 T hn
  · exact h1 T ⟨mem_closedBall_zero_iff.2 (not_lt.1 hn), hT, hle_123⟩

section Frame

variable (S : Frame k d) (w : GaloisEquivariantPlaneData k d) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop}

private lemma separable_root_control (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (h_loc_19040 : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hei_109 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, EquivariantDomainMap w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {x h : ℝ} (hx : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2)) (hxl : ∀ τ, EquivariantDomainMap w x τ)
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (S.Y j (w, x, h)) z < ρ ↔ dist (S.Y j (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  set A := β₀.re - r / 2 with hA
  set hl := β₀.im - r / 2 with h_loc_23988
  have h_loc_11349 : hl ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2) := ⟨le_rfl, by linarith⟩
  have wed_100 : dist (S.Y j (w, x, h)) z < ρ ↔ dist (S.Y j (w, x, hl)) z < ρ := by
    refine preconnected_local_choice hsep isPreconnected_Icc (γ := fun τ => S.Y j (w, x, τ)) ?_ ?_ hh h_loc_11349 hz
    · refine fun τ _ => ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (g := S.Y j) (f := fun τ : ℝ => (w, x, τ)) ((S.line w x τ hxl).2.1 j)
        (by fun_prop)
    · exact fun τ hτ => h_loc_19040 _ (rectangle_mem_ball hr hx hτ) _ (branch_value_is_root S w hxl τ j)
  have h_loc_3500 : ∀ τ, EquivariantDomainMap w A τ := fun τ => hreg _ ⟨le_rfl, by simp only [hA]; linarith⟩
    (not_mem_ball_of_re_gap hr (by simp only [hA]; rw [show β₀.re - r / 2 - β₀.re = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]))
  have hadm : SmallRangeSequence w A x hl := by
    refine ⟨hx.1, fun τ => ⟨h_loc_3500 τ, hxl τ⟩, fun x' hx' => hreg _ ⟨hx'.1, hx'.2.trans hx.2⟩ ?_⟩
    exact not_mem_ball_of_im_gap hr (by simp only [h_loc_23988]; rw [show β₀.im - r / 2 - β₀.im = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)])
  obtain ⟨η, hη, h_loc_13140, h_loc_9023, h_le_7752⟩ := S.cross w A x hl j hadm
  rw [hei_109 x hx.1 hx.2 hxl, Equiv.Perm.one_apply] at h_le_7752
  have hc : dist (η x) z < ρ ↔ dist (η A) z < ρ := by
    refine preconnected_local_choice hsep isPreconnected_Icc hη ?_ ⟨hx.1, le_rfl⟩ ⟨le_rfl, hx.1⟩ hz
    exact fun x' hx' => h_loc_19040 _ (rectangle_mem_ball hr ⟨hx'.1, hx'.2.trans hx.2⟩ h_loc_11349) _ (h_loc_13140 x' hx')
  rw [wed_100, ← h_le_7752, hc, h_loc_9023]

theorem local_root_separation (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (h_loc_19040 : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hei_109 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, EquivariantDomainMap w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {x x' h : ℝ} (hx : β₀.re - r / 2 ≤ x) (hx' : x' ≤ β₀.re + r / 2) (hadm : SmallRangeSequence w x x' h)
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (S.Y (S.M w x x' h j) (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (S.Y j (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  have hxI : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨hx, hadm.1.trans hx'⟩
  have h_mem_1888 : x' ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨hx.trans hadm.1, hx'⟩
  obtain ⟨η, hη, h_loc_13140, h_le_7752, h_loc_9294⟩ := S.cross w x x' h j hadm
  have hc : dist (η x') z < ρ ↔ dist (η x) z < ρ := by
    refine preconnected_local_choice hsep isPreconnected_Icc hη ?_ ⟨hadm.1, le_rfl⟩ ⟨le_rfl, hadm.1⟩ hz
    exact fun y hy => h_loc_19040 _ (rectangle_mem_ball hr ⟨hx.trans hy.1, hy.2.trans hx'⟩ hh) _ (h_loc_13140 y hy)
  rw [← separable_root_control S w hr hsep hreg h_loc_19040 hei_109 h_mem_1888 (fun τ => (hadm.2.1 τ).2) hh _ hz, ← h_loc_9294, hc, h_le_7752,
    separable_root_control S w hr hsep hreg h_loc_19040 hei_109 hxI (fun τ => (hadm.2.1 τ).1) hh _ hz]

theorem local_separable_root_branches (hk : 0 < k) (hr : 0 < r) (hP : IndexedResidueComparison)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (h_loc_19040 : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hei_109 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, EquivariantDomainMap w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {q : ℂ × ℂ} (hq : q.1 ∈ ball β₀ (r / 4)) {v : Fin k} (wed_100 : plane_branch_condition S w q v) {z : ℂ} (hz : P z)
    (hqz : dist q.2 z < ρ) : dist (S.Y v (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  have h_loc_3709 : ‖q.1 - β₀‖ < r / 4 := by rw [← Complex.dist_eq]; exact hq
  have twisted_real_part_cosine_bound : |q.1.re - β₀.re| < r / 4 :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (q.1 - β₀)) h_loc_3709
  have has_fderiv_at_im_of_has_deriv_at : |q.1.im - β₀.im| < r / 4 :=
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (q.1 - β₀)) h_loc_3709
  rw [abs_lt] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have hfin : (Complex.re '' {T : ℂ | ¬(w.F T).Separable}).Finite :=
    (((hP k d hk).2.2 w).2.1).image _
  have decode_assignment : ∀ᶠ b in 𝓝[>] q.1.re, dist (S.Y v (w, b, q.1.im)) z < ρ :=
    wed_100.eventually (isOpen_ball.mem_nhds (mem_ball.2 hqz))
  have E2 : ∀ᶠ b in 𝓝[>] q.1.re, b < β₀.re + r / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have indexed_polynomial_row : ∀ᶠ b in 𝓝[>] q.1.re, q.1.re < b := self_mem_nhdsWithin
  have finitary_prime_condition : ∀ᶠ b in 𝓝[>] q.1.re, ∀ c ∈ Complex.re '' {T : ℂ | ¬(w.F T).Separable}, b ≠ c := by
    refine (Filter.eventually_all_finite hfin).2 fun c _ => ?_
    by_cases hc : c ≤ q.1.re
    · filter_upwards [indexed_polynomial_row] with b hb
      exact (lt_of_le_of_lt hc hb).ne'
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hc))] with b hb
      exact (show b < c from hb).ne
  obtain ⟨b, h1, h2, h3, h4⟩ := (decode_assignment.and (E2.and (indexed_polynomial_row.and finitary_prime_condition))).exists
  have hbl : ∀ τ, EquivariantDomainMap w b τ := by
    intro τ
    by_contra hns
    exact h4 _ ⟨⟨b, τ⟩, hns, rfl⟩ rfl
  have hx : b ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨by linarith, h2.le⟩
  have hh : q.1.im ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2) := ⟨by linarith, by linarith⟩
  exact (separable_root_control S w hr hsep hreg h_loc_19040 hei_109 hx hbl hh v hz).1 h1

end Frame

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition.ContinuousPolynomialMap
