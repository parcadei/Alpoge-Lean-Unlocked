import Mathlib
import P.IsCurveFunctionField_M20694
import P.LocalFactorCongruence_M08580

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def bidegree_relation_map {W : Type*} [AddCommGroup W] [Module L W] (characteristic_locus : L[X][X])
    (zero_free_polydisc_iff_ring_bifiltration : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × bidegree_submodule (L := L) r s) →ₗ[L] L[X][X] :=
  zero_free_polydisc_iff_ring_bifiltration.comp (LinearMap.fst L W (bidegree_submodule r s)) - (LinearMap.mulLeft L characteristic_locus).comp
    ((bidegree_submodule r s).subtype.comp (LinearMap.snd L W (bidegree_submodule r s)))

theorem bidegree_linear_map_apply {W : Type*} [AddCommGroup W] [Module L W] (characteristic_locus : L[X][X])
    (zero_free_polydisc_iff_ring_bifiltration : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × bidegree_submodule (L := L) r s) :
    bidegree_relation_map characteristic_locus zero_free_polydisc_iff_ring_bifiltration r s x = zero_free_polydisc_iff_ring_bifiltration x.1 - characteristic_locus * (x.2 : L[X][X]) := rfl

noncomputable def polynomial_linear_lift : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def bidegree_multiplication_map (G : L[X][X]) (r s n : ℕ) :
    (bidegree_submodule (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((bidegree_submodule r s).subtype.comp (LinearMap.fst L _ _)) -
    polynomial_linear_lift.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem bidegree_coefficient_formula (G : L[X][X]) (r s n : ℕ) (c : bidegree_submodule (L := L) r s × degreeLT L n) :
    bidegree_multiplication_map G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def bidegree_component (characteristic_locus : L[X][X]) (r s : ℕ) : bidegree_submodule (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L characteristic_locus).comp (bidegree_submodule r s).subtype

theorem bidegree_restriction_formula (characteristic_locus : L[X][X]) (r s : ℕ) (R : bidegree_submodule (L := L) r s) :
    bidegree_component characteristic_locus r s R = characteristic_locus * (R : L[X][X]) := rfl

end C

theorem exists_dvd_of_box_dimension {characteristic_locus : L[X][X]} (h_mem_495 : characteristic_locus ≠ 0) {p q : ℕ} (hp : degree_of_var_sub_const_le_one characteristic_locus ≤ p) (hq : bivariate_degree_1 characteristic_locus ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (zero_free_polydisc_iff_ring_bifiltration : W →ₗ[L] L[X][X])
    (hps : ∀ c, zero_free_polydisc_iff_ring_bifiltration c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - degree_of_var_sub_const_le_one characteristic_locus) * (q + 1 - bivariate_degree_1 characteristic_locus) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ characteristic_locus ∣ zero_free_polydisc_iff_ring_bifiltration c := by
  classical
  set a := degree_of_var_sub_const_le_one characteristic_locus
  set b := bivariate_degree_1 characteristic_locus
  have hmem : ∀ x : W × NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (p - a) (q - b),
      zero_free_polydisc_iff_ring_bifiltration x.1 - characteristic_locus * (x.2 : L[X][X]) ∈ NumberFieldPolynomials_1.C.bidegree_submodule (L := L) p q := by
    intro x
    have h1 := NumberFieldPolynomials_1.C.tmul_mul_mem_box (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (NumberFieldPolynomials_1.C.mem_bidegree_iff_box.mp x.2.2)
    have h2 := NumberFieldPolynomials_1.C.box_mono_2 (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (NumberFieldPolynomials_1.C.bidegree_submodule p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (p - a) (q - b)) →ₗ[L]
      NumberFieldPolynomials_1.C.bidegree_submodule (L := L) p q, ∀ x, (T x : L[X][X]) = zero_free_polydisc_iff_ring_bifiltration x.1 - characteristic_locus * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (NumberFieldPolynomials_1.C.bidegree_relation_map characteristic_locus zero_free_polydisc_iff_ring_bifiltration (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← NumberFieldPolynomials_1.uniformized_torsion_subgroup (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, NumberFieldPolynomials_1.uniformized_torsion_subgroup] at hrn
  have exists_det_difference_representation : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = BoundedProductRing at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have eva_108 : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at exists_det_difference_representation
    exact lt_irrefl 0 exists_det_difference_representation
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  rw [LinearMap.mem_ker] at hx
  have hx' : zero_free_polydisc_iff_ring_bifiltration x.1 - characteristic_locus * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : characteristic_locus * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left h_mem_495
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem card_le_fibers_mul_degree {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) (Z : Finset (L × L))
    (int_109 : ∀ z ∈ Z, z ∈ affine_ratio_polynomial_locus characteristic_locus) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * bivariate_degree_1 characteristic_locus := by
  classical
  calc Z.card ≤ bivariate_degree_1 characteristic_locus * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro map_zeta_ratio_inv_action coordinate_height_bound_one determinant_product_equations_of_fintype hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at coordinate_height_bound_one hz2
          exact Prod.ext (coordinate_height_bound_one.2.trans hz2.2.symm) h
        rw [← this]
        apply NumberFieldPolynomials_1.C.prime_matrix_vector_criterion h_mem_495 x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact int_109 z hz
    _ ≤ bivariate_degree_1 characteristic_locus * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * bivariate_degree_1 characteristic_locus := Nat.mul_comm _ _

end C

theorem card_common_zeros_le_of_not_dvd {m : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ characteristic_locus ∣ G) (Z : Finset (L × L))
    (int_109 : ∀ z ∈ Z, z ∈ affine_ratio_polynomial_locus characteristic_locus ∧ z ∈ affine_ratio_polynomial_locus G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have harnack_imaginary_part := h_mem_495.2.1
  have ham := h_mem_495.2.2.1
  have hb1 := h_mem_495.2.2.2.1
  have dedekind_bound_of_eliminant := h_mem_495.2.2.2.2
  have hm : 1 ≤ m := harnack_imaginary_part.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with h_arg_11927
    have hne_106 : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [hne_106, h, C_0]
      exact dvd_zero _
    have h_le_1675 : g.natDegree ≤ p := by
      have := hG.1
      rw [hne_106] at this
      unfold degree_of_var_sub_const_le_one at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := NumberFieldPolynomials_1.C.card_le_fibers_mul_degree h_mem_495 Z (fun z hz => (int_109 z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (int_109 z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [hne_106, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans h_le_1675
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 dedekind_bound_of_eliminant
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := degree_of_var_sub_const_le_one characteristic_locus with h_arg_1638
    set b := bivariate_degree_1 characteristic_locus with h_arg_11181
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨zero_free_polydisc_iff_ring_bifiltration, h_arg_8419⟩ : ∃ zero_free_polydisc_iff_ring_bifiltration : (NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, zero_free_polydisc_iff_ring_bifiltration c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨NumberFieldPolynomials_1.C.bidegree_multiplication_map G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, zero_free_polydisc_iff_ring_bifiltration c ∈ box n (q + b - 1) := by
      intro c
      rw [h_arg_8419]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := NumberFieldPolynomials_1.C.tmul_mul_mem_box (NumberFieldPolynomials_1.C.mem_bidegree_iff_box.mp c.1.2) hG
        exact NumberFieldPolynomials_1.C.box_mono_2 (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := NumberFieldPolynomials_1.C.constant_mem_box (NumberFieldPolynomials_1.C.nat_degree_le_of_mem_degree_lt c.2.2)
        exact NumberFieldPolynomials_1.C.box_mono_2 le_rfl (Nat.zero_le _) this
      exact (NumberFieldPolynomials_1.C.bidegree_submodule n (q + b - 1)).sub_mem h1 h2
    have h_mem_1994 : Module.finrank L (NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, NumberFieldPolynomials_1.uniformized_torsion_subgroup, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [h_mem_1994]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have spe_100 : b - 1 + 1 = b := by omega
      rw [e1, e2, spe_100]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := NumberFieldPolynomials_1.exists_dvd_of_box_dimension (NumberFieldPolynomials_1.C.IsCurveFunctionField.local_factor_congruence h_mem_495) (p := n) (q := q + b - 1) han (by omega) zero_free_polydisc_iff_ring_bifiltration hps hW
    rw [h_arg_8419] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro hlo_118
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [hlo_118, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp h_mem_495.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra eva_108
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact eva_108 hS
          have := (NumberFieldPolynomials_1.C.mem_bidegree_iff_box.mp c.1.2).2
          rw [hS, NumberFieldPolynomials_1.C.bivariate_degree_mul (NumberFieldPolynomials_1.C.IsCurveFunctionField.local_factor_congruence h_mem_495) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using hlo_118))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have h_loc_25054 : characteristic_locus.evalEval z.1 z.2 = 0 := (int_109 z hz).1
      have h_loc_3456 : G.evalEval z.1 z.2 = 0 := (int_109 z hz).2
      rw [h_loc_25054, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, h_loc_3456, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := NumberFieldPolynomials_1.C.card_le_fibers_mul_degree h_mem_495 Z (fun z hz => (int_109 z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (NumberFieldPolynomials_1.C.nat_degree_le_of_mem_degree_lt c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul dedekind_bound_of_eliminant dedekind_bound_of_eliminant))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham dedekind_bound_of_eliminant))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def place_evaluation_map (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem restriction_eq_eval_eval (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    place_evaluation_map Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def bidegree_evaluation_submodule (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (bidegree_submodule p q).map (place_evaluation_map Z)

end C

theorem vanishing_of_many_curve_points_2 {m k : ℕ} {characteristic_locus : L[X][X]} (h_mem_495 : IsCurveFunctionField m characteristic_locus) {Z : Set (L × L)}
    (int_109 : Z ⊆ affine_ratio_polynomial_locus characteristic_locus) (rational_matrix_subspace_power_bounds : Finset (L × L)) (map_zeta_ratio : (rational_matrix_subspace_power_bounds : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < rational_matrix_subspace_power_bounds.card) (hk : m ≤ k) :
    (∀ f ∈ C.bidegree_evaluation_submodule Z k k, (∀ z : Z, (z : L × L) ∈ rational_matrix_subspace_power_bounds → f z = 0) → f = 0) ∧
      Module.finrank L (C.bidegree_evaluation_submodule Z k k) = (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1) - degree_of_var_sub_const_le_one characteristic_locus * bivariate_degree_1 characteristic_locus := by
  classical
  have h_loc_12033 : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ rational_matrix_subspace_power_bounds, z ∈ affine_ratio_polynomial_locus G) → characteristic_locus ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := NumberFieldPolynomials_1.card_common_zeros_le_of_not_dvd h_mem_495 hG hnd rational_matrix_subspace_power_bounds (fun z hz => ⟨int_109 (map_zeta_ratio hz), h0 z hz⟩)
    have h2 : rational_matrix_subspace_power_bounds.card ≤ 2 * m ^ 2 * k := by
      calc rational_matrix_subspace_power_bounds.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have h_mem_816 : ∀ G : L[X][X], characteristic_locus ∣ G → ∀ z ∈ Z, z ∈ affine_ratio_polynomial_locus G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (characteristic_locus * R) = 0
    have h := int_109 hz
    change characteristic_locus.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := h_loc_12033 G hG (fun z hz => h0 ⟨z, map_zeta_ratio hz⟩ hz)
    funext z
    exact h_mem_816 G hd z z.2
  · set a := degree_of_var_sub_const_le_one characteristic_locus
    set b := bivariate_degree_1 characteristic_locus
    have hak : a ≤ k := h_mem_495.2.2.1.trans hk
    have h_loc_1268 : b ≤ k := h_mem_495.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : NumberFieldPolynomials_1.C.bidegree_submodule (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = NumberFieldPolynomials_1.C.place_evaluation_map Z (G : L[X][X])) ∧ LinearMap.range T = NumberFieldPolynomials_1.C.bidegree_evaluation_submodule Z k k :=
      ⟨(NumberFieldPolynomials_1.C.place_evaluation_map Z).comp (NumberFieldPolynomials_1.C.bidegree_submodule k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (k - a) (k - b),
        characteristic_locus * (R : L[X][X]) ∈ NumberFieldPolynomials_1.C.bidegree_submodule (L := L) k k := by
      intro R
      have := NumberFieldPolynomials_1.C.tmul_mul_mem_box (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (NumberFieldPolynomials_1.C.mem_bidegree_iff_box.mp R.2)
      exact NumberFieldPolynomials_1.C.box_mono_2 (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : NumberFieldPolynomials_1.C.bidegree_submodule (L := L) (k - a) (k - b) →ₗ[L]
        NumberFieldPolynomials_1.C.bidegree_submodule (L := L) k k, ∀ R, (M R : L[X][X]) = characteristic_locus * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (NumberFieldPolynomials_1.C.bidegree_component characteristic_locus (k - a) (k - b)) hmem, fun R => rfl⟩
    have h_inj_53 : Function.Injective M := by
      intro R S h
      have h' : characteristic_locus * (R : L[X][X]) = characteristic_locus * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (NumberFieldPolynomials_1.C.IsCurveFunctionField.local_factor_congruence h_mem_495) h')
    have exists_det_difference_representation : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact h_mem_816 _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := h_loc_12033 G (NumberFieldPolynomials_1.C.mem_bidegree_iff_box.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, map_zeta_ratio hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, h_loc_24413⟩ := NumberFieldPolynomials_1.C.exists_box_quotient_of_divisibility (NumberFieldPolynomials_1.C.IsCurveFunctionField.local_factor_congruence h_mem_495)
          (NumberFieldPolynomials_1.C.mem_bidegree_iff_box.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact h_loc_24413.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← exists_det_difference_representation, LinearMap.finrank_range_of_inj h_inj_53, NumberFieldPolynomials_1.uniformized_torsion_subgroup, NumberFieldPolynomials_1.uniformized_torsion_subgroup] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, h_loc_1268] at hrn
    zify [hab]
    linear_combination hrn

end NumberFieldPolynomials_1
