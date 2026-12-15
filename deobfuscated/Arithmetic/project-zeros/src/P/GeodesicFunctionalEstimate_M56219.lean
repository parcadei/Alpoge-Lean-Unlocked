module
public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {k : Type} [Field k]

namespace PolynomialSubmodule

private def projective_factor_product (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem infinity_coordinate_coeff (d j : ℕ) (F G : k[X]) : projective_factor_product d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem finite_coordinate_taylor_coeff (d j : ℕ) (a : k) (F G : k[X]) :
    projective_factor_product d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [projective_factor_product, smul_eq_C_mul]

private theorem geodesic_functional_estimate (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, projective_factor_product d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => projective_factor_product d p.1.1 p.2 ∘ₗ
      ((degreeLT k (d + 1)).subtype.prodMap (degreeLT k (d + 1)).subtype)
  have hW : Module.finrank k (degreeLT k (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv k (d + 1)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank k ((Σ v : N, Fin (e v)) → k) <
      Module.finrank k (degreeLT k (d + 1) × degreeLT k (d + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Module.finrank_prod, hW]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort N e, hsum]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Φ.ker_ne_bot_of_finrank_lt hdim)
  have exists_weighted_homogeneous_monic_relation : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, exists_weighted_homogeneous_monic_relation _, exists_weighted_homogeneous_monic_relation _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v wed_100 j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, wed_100⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem prime_measure_finite_set_bound {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (h_diff_80 : F.natDegree ≤ d) (hL : h.natDegree + polynomial_pair_index f g ≤ d)
    (hc : ∀ j < e, projective_factor_product d v j (F, G) = 0) (wed_100 : projective_polynomial_combination v f g ≠ 0) :
    e - finite_place_order v (d - polynomial_pair_index f g) h ≤ finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) := by
  induction v with
  | infty =>
    simp only [projective_polynomial_combination, finite_place_order, OnePoint.elim_infty] at wed_100 ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh wed_100
    have h_loc_23264 : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh wed_100]
    have h_le_4646 : f.natDegree ≤ polynomial_pair_index f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [infinity_coordinate_coeff, Nat.sub_sub_self h_diff_80] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [projective_polynomial_combination, finite_place_order, OnePoint.elim_some] at wed_100 ⊢
    have height_bound_prod : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have eva_108 : h * (g - C a * f) ≠ 0 := mul_ne_zero hh wed_100
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, height_bound_prod]; exact eva_108
      · have := hc j hj
        rwa [finite_coordinate_taylor_coeff] at this
    rw [height_bound_prod, rootMultiplicity_mul eva_108] at hle
    omega

private theorem sum_root_multiplicity_le_nat_degree (S : Finset k) (h : k[X]) :
    ∑ a ∈ S, rootMultiplicity a h ≤ h.natDegree := by
  classical
  calc ∑ a ∈ S, rootMultiplicity a h = ∑ a ∈ S, h.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ S ∪ h.roots.toFinset, h.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ h.roots.toFinset, h.roots.count a := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
        exact Multiset.count_eq_zero.2 fun hm => ha (Multiset.mem_toFinset.2 hm)
    _ = Multiset.card h.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

private theorem sum_finite_place_order_le_degree (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, finite_place_order v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, finite_place_order v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [finite_place_order]
    | coe a => simp [finite_place_order]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using sum_root_multiplicity_le_nat_degree (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ wed_100
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ wed_100
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem rational_map_fixed_point {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (wed_100 : projective_polynomial_combination v f g ≠ 0)
    (hpos : 0 < finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g)) : rational_map_apply f g v = v := by
  induction v with
  | infty =>
    simp only [projective_polynomial_combination, finite_place_order, rational_map_apply, OnePoint.elim_infty] at wed_100 hpos ⊢
    have hc : f.coeff (polynomial_pair_index f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [tangent_minor_cross_identity, if_pos hc]
  | coe a =>
    simp only [projective_polynomial_combination, finite_place_order, rational_map_apply, OnePoint.elim_some] at wed_100 hpos ⊢
    have scaled_root_bound : (g - C a * f).IsRoot a := (rootMultiplicity_pos wed_100).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := scaled_root_bound.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have period_pairing_add_left_1 : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [tangent_minor_cross_identity, if_neg period_pairing_add_left_1, hga, mul_div_cancel_right₀ _ period_pairing_add_left_1]

private theorem projective_combination_ne_zero_1 {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ polynomial_pair_index f g) (v : OnePoint k) :
    projective_polynomial_combination v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [projective_polynomial_combination, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [polynomial_pair_index, hg] at hL
  | coe a =>
    simp only [projective_polynomial_combination, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold polynomial_pair_index at hL
    omega

private theorem projective_zero_unique {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (wed_100 : projective_polynomial_combination v f g = 0) (hw : projective_polynomial_combination w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [projective_polynomial_combination, OnePoint.elim_infty, OnePoint.elim_some] at wed_100 hw
      rw [wed_100, mul_zero, sub_zero] at hw
      exact absurd ⟨wed_100, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [projective_polynomial_combination, OnePoint.elim_infty, OnePoint.elim_some] at wed_100 hw
      rw [hw, mul_zero, sub_zero] at wed_100
      exact absurd ⟨hw, wed_100⟩ hnz
    | coe b =>
      simp only [projective_polynomial_combination, OnePoint.elim_some] at wed_100 hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - wed_100
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at wed_100
      exact hnz ⟨hf, wed_100⟩

private theorem order_zero_of_valuation_one {f g : k[X]} (hL : polynomial_pair_index f g = 0) (v : OnePoint k) :
    finite_place_order v 0 (projective_polynomial_combination v f g) = 0 := by
  induction v with
  | infty => simp [finite_place_order, projective_polynomial_combination]
  | coe a =>
    simp only [finite_place_order, projective_polynomial_combination, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold polynomial_pair_index at hL; omega
    have hg : g.natDegree = 0 := by unfold polynomial_pair_index at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end PolynomialSubmodule

theorem exists_integral_curve_polynomial (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (h_loc_7251 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ polynomial_pair_index f g ∧ polynomial_pair_index f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - polynomial_pair_index f g ∧ ∀ v ∈ N, projective_polynomial_combination v f g ≠ 0 ∧
        (c v < e v → rational_map_apply f g v = v ∧ e v - c v ≤ finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g)) := by
  classical
  obtain ⟨F, G, hFG, h_diff_80, h_loc_19712, hc⟩ := PolynomialSubmodule.geodesic_functional_estimate N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have exists_weighted_homogeneous_monic_relation : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_loc_13041 hp
    rw [hP, natDegree_mul hh hp] at h_loc_13041
    exact h_loc_13041
  have h_le_545 : h.natDegree ≤ d := by
    by_cases eq_zero_of_rat_mul_integral : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, eq_zero_of_rat_mul_integral, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := exists_weighted_homogeneous_monic_relation hG h_loc_19712 hg0
      omega
    · have := exists_weighted_homogeneous_monic_relation hF h_diff_80 eq_zero_of_rat_mul_integral
      omega
  have h_le_2070 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_loc_13041
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact exists_weighted_homogeneous_monic_relation hP h_loc_13041 hp
  have h_le_6417 : h.natDegree + polynomial_pair_index f g ≤ d := by
    have := h_le_2070 hF h_diff_80
    have := h_le_2070 hG h_loc_19712
    unfold polynomial_pair_index
    omega
  have ind_103 : ∀ v ∈ N, projective_polynomial_combination v f g ≠ 0 →
      e v - finite_place_order v (d - polynomial_pair_index f g) h ≤ finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) :=
    fun v wed_100 eva_108 => PolynomialSubmodule.prime_measure_finite_set_bound hh hF hG h_diff_80 h_le_6417 (hc v wed_100) eva_108
  have h_le_6154 : ∑ v ∈ N, finite_place_order v (d - polynomial_pair_index f g) h ≤ d - polynomial_pair_index f g :=
    PolynomialSubmodule.sum_finite_place_order_le_degree N (by omega)
  have coefficient_norm_4 : 1 ≤ polynomial_pair_index f g := by
    by_contra h_lt_325
    have h_lt_325 : polynomial_pair_index f g = 0 := by omega
    have int_109 : (N.filter fun v => projective_polynomial_combination v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v wed_100 w hw =>
        PolynomialSubmodule.projective_zero_unique hfg (Finset.mem_filter.1 wed_100).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => projective_polynomial_combination v f g = 0)
    obtain ⟨v, wed_100, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬projective_polynomial_combination v f g = 0).card by omega)
    rw [Finset.mem_filter] at wed_100 hw
    have exi_115 := ind_103 v wed_100.1 wed_100.2
    have h_loc_21868 := ind_103 w hw.1 hw.2
    rw [h_lt_325, PolynomialSubmodule.order_zero_of_valuation_one h_lt_325] at exi_115 h_loc_21868
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset wed_100.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => finite_place_order u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [h_lt_325] at h_le_6154
    have := h_loc_7251 v wed_100.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, coefficient_norm_4, by omega, fun v => finite_place_order v (d - polynomial_pair_index f g) h, h_le_6154, fun v wed_100 => ?_⟩
  have eva_108 := PolynomialSubmodule.projective_combination_ne_zero_1 hfg coefficient_norm_4 v
  refine ⟨eva_108, fun hlt => ?_⟩
  have hlt' : finite_place_order v (d - polynomial_pair_index f g) h < e v := hlt
  have hle := ind_103 v wed_100 eva_108
  exact ⟨PolynomialSubmodule.rational_map_fixed_point hfg eva_108 (by omega), hle⟩

end ExtendedRiemannHypothesis_1.ring_lift_compatible
