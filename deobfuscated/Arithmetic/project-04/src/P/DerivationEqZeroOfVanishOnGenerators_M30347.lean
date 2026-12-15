module
public import P.PointsGaloisRelated_M48646

public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open AbcStatement_1 WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def weierstrass_coordinate (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def weierstrass_period_function_1 (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * weierstrass_coordinate W L z - W.a₃) / 2

private lemma period_coordinates_satisfy_equation (hL : is_period_pair W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (weierstrass_coordinate W L z) (weierstrass_period_function_1 W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [weierstrass_period_function_1, weierstrass_coordinate, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma weierstrass_period_neg (s z : ℂ) :
    W.toAffine.negY (weierstrass_coordinate W L z) (weierstrass_period_function_1 W L s z) = weierstrass_period_function_1 W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, weierstrass_period_function_1]
  ring

private lemma exists_sign_weierstrass_uniformization (hL : is_period_pair W L) {φ : ℂ →+ W.toAffine.Point}
    (exists_det_difference_representation : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (weierstrass_coordinate W L z) (weierstrass_period_function_1 W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((exists_det_difference_representation z).1 hφ) hz
  · have hxz : x = weierstrass_coordinate W L z := by simpa [hφ, Point.xRep, weierstrass_coordinate] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (period_coordinates_satisfy_equation    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [weierstrass_period_neg] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : is_period_pair W L) {φ : ℂ →+ W.toAffine.Point}
  (exists_det_difference_representation : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL exists_det_difference_representation hx

private lemma weierstrass_coordinate_ne_of_incongruent {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : weierstrass_coordinate W L z ≠ weierstrass_coordinate W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx hz
  obtain ⟨t, -, h', ht⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((exists_det_difference_representation _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((exists_det_difference_representation _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma derivation_eq_zero_of_vanish_on_generators {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, det_eq_weight_two_minor, h, hs⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (exists_det_difference_representation _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, weierstrass_period_neg] at e
  have hy := e.2
  simp only [weierstrass_period_function_1] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * det_eq_weight_two_minor

private lemma derivation_uniformizer_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx hz
  refine h2 ((exists_det_difference_representation _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [weierstrass_period_neg]
  simp only [weierstrass_period_function_1, h0, mul_zero]

private lemma period_point_sign_comparison {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (weierstrass_coordinate W L z) (weierstrass_period_function_1 W L s z) h)
    (ht : φ w = .some (weierstrass_coordinate W L w) (weierstrass_period_function_1 W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have eva_108 := weierstrass_coordinate_ne_of_incongruent hL exists_det_difference_representation hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne eva_108] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne eva_108] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne eva_108, addX] at e1 e2
  have hd : weierstrass_coordinate W L z - weierstrass_coordinate W L w ≠ 0 := sub_ne_zero.2 eva_108
  generalize hl₁ : (weierstrass_period_function_1 W L s z - weierstrass_period_function_1 W L t w) / (weierstrass_coordinate W L z - weierstrass_coordinate W L w) = l₁
    at e1
  generalize hl₂ : (weierstrass_period_function_1 W L s z - W.toAffine.negY (weierstrass_coordinate W L w) (weierstrass_period_function_1 W L t w)) /
    (weierstrass_coordinate W L z - weierstrass_coordinate W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [weierstrass_period_neg] at hl₂
  simp only [weierstrass_period_function_1, weierstrass_coordinate] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def coordinate_prime_support (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma coordinate_prime_support_countable (w : ℂ) : (coordinate_prime_support L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma connected_compl_coordinate_support (w : ℂ) : IsConnected (coordinate_prime_support L w)ᶜ :=
  (coordinate_prime_support_countable w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : is_period_pair W L) {φ : ℂ →+ W.toAffine.Point}
  (exists_det_difference_representation : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL exists_det_difference_representation hx

private lemma period_point_addition {w : ℂ} (hw : w ∉ L.lattice) (exists_norm_reduction : w + w ∉ L.lattice) {a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant : ℂ}
    (ha : a ∈ (coordinate_prime_support L w)ᶜ) (hb : b ∈ (coordinate_prime_support L w)ᶜ) {h h'}
    (hsa : φ a = .some (weierstrass_coordinate W L a) (weierstrass_period_function_1 W L uniform_bound_self_adjoint_integral_matrix a) h)
    (qua_113 : φ b = .some (weierstrass_coordinate W L b) (weierstrass_period_function_1 W L exists_subst_hom_preserving_constant b) h') : uniform_bound_self_adjoint_integral_matrix = exists_subst_hom_preserving_constant := by
  obtain ⟨t, height_pair_one, h₀, ht⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx hw
  have h_mem_1677 := derivation_uniformizer_ne_zero hL exists_det_difference_representation hx hw exists_norm_reduction
  have h_loc_11548 : ∀ {z}, z ∈ (coordinate_prime_support L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [coordinate_prime_support, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (coordinate_prime_support L w)ᶜ →
      φ z = .some (weierstrass_coordinate W L z) (weierstrass_period_function_1 W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨coordinate_height_bound_one, hz2, hz3, h_loc_4792⟩ := h_loc_11548 hz
    have hQ := derivation_uniformizer_ne_zero hL exists_det_difference_representation hx coordinate_height_bound_one h_loc_4792
    simp only [f, period_point_sign_comparison hL exists_det_difference_representation hx coordinate_height_bound_one hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (coordinate_prime_support L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (h_loc_11548 hz).1) fun z hz => derivation_uniformizer_ne_zero hL exists_det_difference_representation hx (h_loc_11548 hz).1 (h_loc_11548 hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (h_loc_11548 hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (h_loc_11548 hz).2.1)
    · exact (hP.mono fun z hz => (h_loc_11548 hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (coordinate_prime_support L w)ᶜ := by
    intro z hz
    obtain ⟨s, det_eq_weight_two_minor, h'', hs⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx (h_loc_11548 hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * det_eq_weight_two_minor + L.derivWeierstrassP w ^ 2 * height_pair_one
  have key : f a = f b := by
    rcases (connected_compl_coordinate_support w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => h_mem_1677 with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb qua_113] at key
  have exc_101 : t ≠ 0 := by rintro rfl; norm_num at height_pair_one
  exact mul_right_cancel₀ exc_101 (mul_right_cancel₀ h_mem_1677 key)

private lemma period_point_addition_aux {a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant : ℂ} (ha : a ∉ L.lattice) (polynomial_differentiation : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (weierstrass_coordinate W L a) (weierstrass_period_function_1 W L uniform_bound_self_adjoint_integral_matrix a) h)
    (qua_113 : φ b = .some (weierstrass_coordinate W L b) (weierstrass_period_function_1 W L exists_subst_hom_preserving_constant b) h') : uniform_bound_self_adjoint_integral_matrix = exists_subst_hom_preserving_constant := by
  obtain ⟨u, hu⟩ := (((coordinate_prime_support_countable (L := L) a).union (coordinate_prime_support_countable b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, coordinate_prime_support, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, h_loc_2743, hu2⟩, -, valuation_polynomial_data, h_loc_3070, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (coordinate_prime_support L u)ᶜ := by
    intro c hc nor_101 hm hp
    simp only [Set.mem_compl_iff, coordinate_prime_support, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, nor_101⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact period_point_addition hL exists_det_difference_representation hx hu1 hu2 (hmem ha polynomial_differentiation hua h_loc_2743) (hmem hb hb2 valuation_polynomial_data h_loc_3070) hsa qua_113

end Group

private lemma local_weierstrass_coordinate_formula (hL : is_period_pair W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (exists_det_difference_representation : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (h_lt_104 : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (weierstrass_coordinate W L z₀) (weierstrass_period_function_1 W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, exists_det_difference_representation, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx hz
  have hy : weierstrass_period_function_1 W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [weierstrass_period_function_1, weierstrass_coordinate, derivation_eq_zero_of_vanish_on_generators hL exists_det_difference_representation hx hz hz2]
    · rw [period_point_addition_aux hL exists_det_difference_representation hx hz hz2 hz₀ h_lt_104 hs e₀]
      simp [weierstrass_period_function_1, weierstrass_coordinate]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem weierstrass_uniformization_1 : weierstrass_period_condition_6 := by
  intro h_subset_71 W L hL
  obtain ⟨φ, hsurj, exists_det_difference_representation, hx⟩ := h_subset_71 W L hL
  obtain ⟨z₀, hz₀⟩ := (connected_compl_coordinate_support (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, coordinate_prime_support, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨coordinate_height_bound_one, -, -, hz2⟩ := hz₀
  obtain ⟨s, det_eq_weight_two_minor, h, hs⟩ := exists_sign_weierstrass_uniformization hL exists_det_difference_representation hx coordinate_height_bound_one
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination det_eq_weight_two_minor) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact local_weierstrass_coordinate_formula hL hsurj exists_det_difference_representation hx coordinate_height_bound_one hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine local_weierstrass_coordinate_formula hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) coordinate_height_bound_one hz2 ?_
    · simp [hz]
    · simp [exists_det_difference_representation]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (weierstrass_coordinate W L z₀) (weierstrass_period_function_1 W L (-1) z₀) = weierstrass_period_function_1 W L 1 z₀ := by
        rw [weierstrass_period_neg, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
