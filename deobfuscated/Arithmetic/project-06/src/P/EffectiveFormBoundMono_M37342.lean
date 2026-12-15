module
public import P.PolynomialDimensionBound_M19990
import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_sum_le_2 coefficient_height_monomial_le coefficient_height_mul_le coefficient_height_pow_le coefficient_height_prod_le)

namespace exceptional_of_bounded_monic_relations

theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mv_polynomial_mul_bounded_add {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 e P) (hQ : Bounded_1 e' Q) :
    Bounded_1 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  rw [pow_add]
  exact (coefficient_height_mul_le P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

theorem bounded_pow_1 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) (k : ℕ) :
    Bounded_1 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  rw [mul_comm k e, pow_mul]
  exact (coefficient_height_pow_le P k).trans (Nat.pow_le_pow_left hP.2 k)

theorem bounded_finset_prod {σ ι : Type} [Fintype ι] (f : ι → MvPolynomial σ ℤ) {e : ℕ} (hf : ∀ i, Bounded_1 e (f i)) :
    Bounded_1 (Fintype.card ι * e) (∏ i, f i) := by
  refine ⟨(totalDegree_finsetProd _ f).trans ?_, ?_⟩
  · calc ∑ i, (f i).totalDegree ≤ ∑ _i : ι, e := Finset.sum_le_sum fun i _ => (hf i).1
      _ = Fintype.card ι * e := by simp
  · refine (coefficient_height_prod_le Finset.univ f).trans ?_
    calc ∏ i, coefficient_height (f i) ≤ ∏ _i : ι, 2 ^ e := Finset.prod_le_prod fun i _ => (hf i).2
      _ = 2 ^ (Fintype.card ι * e) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

theorem pow_root_eq_sum_mod_monic {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) {W : Polynomial R}
    (hW : W.Monic) {g : ℕ} (hd : W.natDegree ≤ g) {t : K} (ht : W.eval₂ f t = 0) (k : ℕ) :
    t ^ k = ∑ j : Fin (g + 1), f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ (j : ℕ) := by
  have h : (Polynomial.X ^ k : Polynomial R).eval₂ f t = (Polynomial.X ^ k %ₘ W).eval₂ f t := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Polynomial.X ^ k) W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, ht, zero_mul, add_zero]
  rw [Polynomial.eval₂_X_pow] at h
  rw [h, Polynomial.eval₂_eq_sum_range' f
    ((Polynomial.natDegree_modByMonic_le _ hW).trans_lt (Nat.lt_succ_of_le hd)) t]
  exact (Fin.sum_univ_eq_sum_range (fun j => f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ j) (g + 1)).symm

theorem degree_bound_eq_square (g : ℕ) : logarithmic_weight_1 g = polynomial_dimension_bound_1 g * polynomial_dimension_bound_1 g := by
  unfold logarithmic_weight_1 polynomial_dimension_bound_1
  rw [← pow_add]
  congr 1
  ring

theorem cubic_le_degree_bound (g : ℕ) : g * g * g + g * g + 3 * g ≤ polynomial_dimension_bound_1 g := by
  unfold polynomial_dimension_bound_1
  have h : (4 * (g + 1)) ^ 3 = 64 * (g * g * g) + 192 * (g * g) + 192 * g + 64 := by ring
  calc g * g * g + g * g + 3 * g ≤ (4 * (g + 1)) ^ 3 := by rw [h]; linarith [Nat.zero_le (g * g * g), Nat.zero_le (g * g)]
    _ ≤ (4 * (g + 1)) ^ (4 * g + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem scaled_pow_le_polynomial_bound (g : ℕ) : (g + 1) ^ (4 * g) * 4 ≤ polynomial_dimension_bound_1 g := by
  unfold polynomial_dimension_bound_1
  calc (g + 1) ^ (4 * g) * 4 ≤ (4 * (g + 1)) ^ (4 * g) * (4 * (g + 1)) ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          ((show 4 ≤ 4 * (g + 1) by omega).trans (Nat.le_self_pow (by norm_num) _))
    _ = (4 * (g + 1)) ^ (4 * g + 4) := by rw [← pow_add]

theorem degree_bound_strict_growth {n m g : ℕ} (hnm : n < m) (exists_homogeneous_specialization : m ≤ g) :
    2 * (g + 1) ^ m * (g * (g * polynomial_dimension_bound_1 g + (g * g + 1) * polynomial_dimension_bound_1 g) + 1) ^ n <
      (polynomial_dimension_bound_1 g + 1) ^ m := by
  have h4 := scaled_pow_le_polynomial_bound g
  generalize polynomial_dimension_bound_1 g = D at *
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < (g + 1) ^ (4 * g) := by positivity
  have hD : 1 ≤ D := by linarith
  have hs : g * (g * D + (g * g + 1) * D) + 1 ≤ (g + 1) ^ 3 * D := by
    have e : (g + 1) ^ 3 * D = g * (g * D + (g * g + 1) * D) + D * (2 * g * g + 2 * g + 1) := by ring
    have h1 : 1 ≤ D * (2 * g * g + 2 * g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]; linarith
  have hlt : 2 * (g + 1) ^ (4 * k + 1) < D := by
    have h1 : (g + 1) ^ (4 * k + 1) ≤ (g + 1) ^ (4 * g) := Nat.pow_le_pow_right (by omega) (by omega)
    linarith
  calc 2 * (g + 1) ^ (k + 1) * (g * (g * D + (g * g + 1) * D) + 1) ^ n
      ≤ 2 * (g + 1) ^ (k + 1) * ((g + 1) ^ 3 * D) ^ k := by
        refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (by omega : n ≤ k)).trans ?_)
        exact Nat.pow_le_pow_left hs k
    _ = 2 * (g + 1) ^ (4 * k + 1) * D ^ k := by
        rw [mul_pow, ← pow_mul, show 4 * k + 1 = (k + 1) + 3 * k by ring, pow_add]; ring
    _ < D * D ^ k := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = D ^ (k + 1) := by ring
    _ ≤ (D + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _

theorem analytic_bound_of_coeff_vanishing {m g : ℕ} (exists_homogeneous_specialization : m ≤ g) :
    (polynomial_dimension_bound_1 g + 1) ^ m * ((polynomial_dimension_bound_1 g + 1) ^ m *
      2 ^ (g * (g * polynomial_dimension_bound_1 g + (g * g + 1) * polynomial_dimension_bound_1 g))) ≤ 2 ^ logarithmic_weight_1 g := by
  have hc := cubic_le_degree_bound g
  rw [degree_bound_eq_square]
  generalize polynomial_dimension_bound_1 g = D at *
  have h1 : (D + 1) ^ m ≤ 2 ^ (D * g) :=
    calc (D + 1) ^ m ≤ (2 ^ D) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = 2 ^ (D * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (D * g) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left D exists_homogeneous_specialization)
  have h2 : D * g + (D * g + g * (g * D + (g * g + 1) * D)) ≤ D * D := by
    have e : D * g + (D * g + g * (g * D + (g * g + 1) * D)) = D * (g * g * g + g * g + 3 * g) := by ring
    rw [e]
    exact Nat.mul_le_mul_left D hc
  calc (D + 1) ^ m * ((D + 1) ^ m * 2 ^ (g * (g * D + (g * g + 1) * D)))
      ≤ 2 ^ (D * g) * (2 ^ (D * g) * 2 ^ (g * (g * D + (g * g + 1) * D))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h1)
    _ = 2 ^ (D * g + (D * g + g * (g * D + (g * g + 1) * D))) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (D * D) := Nat.pow_le_pow_right (by norm_num) h2

def polynomial_coefficient_product {σ κ : Type} [Fintype κ] (D g : ℕ) (a : κ → MvPolynomial σ ℤ)
    (W : κ → Polynomial (MvPolynomial σ ℤ)) (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)) : MvPolynomial σ ℤ :=
  ∏ l, a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)

def exists_polynomial_gl_curve_of_nilpotent {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)

theorem extended_exponent_apply {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) (l : κ) : exists_polynomial_gl_curve_of_nilpotent α l = α l :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem bounded_exponent_map_injective {κ : Type} [Fintype κ] {D : ℕ} : Function.Injective (exists_polynomial_gl_curve_of_nilpotent (κ := κ) (D := D)) := by
  intro α β h
  funext l
  have := DFunLike.congr_fun h l
  rw [extended_exponent_apply, extended_exponent_apply] at this
  exact Fin.ext this

theorem bounded_monic_family_eval {σ κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] {D g : ℕ} (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ))
    (hW : ∀ l, (W l).Monic ∧ (W l).natDegree ≤ g)
    (hz : ∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) (α : κ → Fin (D + 1)) :
    ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) =
      ∑ β : κ → Fin (g + 1), aeval y (polynomial_coefficient_product D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
  have hl : ∀ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) = ∑ j : Fin (g + 1),
      aeval y (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff j) * (aeval y (a l) * z l) ^ (j : ℕ) := by
    intro l
    have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
    have hD : aeval y (a l) ^ D = aeval y (a l) ^ (D - α l) * aeval y (a l) ^ (α l : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hα]
    rw [hD, mul_assoc, ← mul_pow, pow_root_eq_sum_mod_monic (aeval y).toRingHom (hW l).1 (hW l).2 (hz l) (α l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  rw [Finset.prod_congr rfl fun l _ => hl l, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, polynomial_coefficient_product, map_prod]

end exceptional_of_bounded_monic_relations

open exceptional_of_bounded_monic_relations in
theorem multivariate_degree_bound_holds : exceptional_of_bounded_monic_relations := by
  intro hMod h_le_2347 σ κ K _ _ _ g y z a W h_le_6449 h_loc_9537 ha hW hz
  classical
  set D := polynomial_dimension_bound_1 g
  set s := g * (g * D + (g * g + 1) * D)
  have hc : ∀ (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)), Bounded_1 s (polynomial_coefficient_product D g a W α β) := by
    intro α β
    have hf : ∀ l, Bounded_1 (g * D + (g * g + 1) * D)
        (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)) := by
      intro l
      have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
      refine mv_polynomial_mul_bounded_add (effective_form_bound_mono ?_ (bounded_pow_1 (ha l).1 (D - α l)))
        (effective_form_bound_mono ?_ (hMod σ (g * g) (α l) (W l) (hW l).1 (hW l).2.2 (β l)))
      · calc (D - α l) * g ≤ D * g := Nat.mul_le_mul_right g (Nat.sub_le _ _)
          _ = g * D := mul_comm _ _
      · exact Nat.mul_le_mul_left _ hα
    exact effective_form_bound_mono (Nat.mul_le_mul_right _ h_loc_9537) (bounded_finset_prod _ hf)
  have hcard : 2 * Fintype.card (κ → Fin (g + 1)) * (s + 1) ^ Fintype.card σ < Fintype.card (κ → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact degree_bound_strict_growth h_le_6449 h_loc_9537
  obtain ⟨ξ, h_ne_zero_246, h_le_668, hξ⟩ := h_le_2347 (κ → Fin (D + 1)) (κ → Fin (g + 1)) σ s (polynomial_coefficient_product D g a W) hc hcard
  refine ⟨∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α), ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp h_ne_zero_246
    intro h0
    have h_loc_16179 : (∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α)).coeff (exists_polynomial_gl_curve_of_nilpotent α₀) = ξ α₀ := by
      rw [coeff_sum, Finset.sum_eq_single α₀]
      · simp
      · intro α _ eva_108
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => absurd (bounded_exponent_map_injective h) eva_108
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h0] at h_loc_16179
    exact hα₀ (by simpa using h_loc_16179.symm)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [id_eq, extended_exponent_apply]
    calc ∑ l, (α l : ℕ) ≤ ∑ _l : κ, D := Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (α l).isLt
      _ = Fintype.card κ * D := by simp
      _ ≤ D * D := Nat.mul_le_mul_right D (h_loc_9537.trans
          (((by omega : g ≤ 3 * g).trans (Nat.le_add_left _ _)).trans (cubic_le_degree_bound g)))
      _ = logarithmic_weight_1 g := (degree_bound_eq_square g).symm
  · show coefficient_height (∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α)) ≤ 2 ^ logarithmic_weight_1 g
    calc coefficient_height (∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α)) ≤ ∑ α, coefficient_height (monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α)) := coefficient_height_sum_le_2 _ _
      _ = ∑ α, (ξ α).natAbs := by simp only [coefficient_height_monomial_le]
      _ ≤ ∑ _α : κ → Fin (D + 1), Fintype.card (κ → Fin (D + 1)) * 2 ^ s :=
          Finset.sum_le_sum fun α _ => h_le_668 α
      _ = (D + 1) ^ Fintype.card κ * ((D + 1) ^ Fintype.card κ * 2 ^ s) := by
          simp [Fintype.card_fin]
      _ ≤ 2 ^ logarithmic_weight_1 g := analytic_bound_of_coeff_vanishing h_loc_9537
  · have hP : (∏ l, aeval y (a l) ^ D) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ha l).2
    have key : (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α)) = 0 := by
      calc (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (exists_polynomial_gl_curve_of_nilpotent α) (ξ α))
          = ∑ α, (ξ α : K) * ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib]
            simp only [extended_exponent_apply, algebraMap_int_eq, eq_intCast]
            ring
        _ = ∑ α, (ξ α : K) * ∑ β : κ → Fin (g + 1),
              aeval y (polynomial_coefficient_product D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [bounded_monic_family_eval y z a W (fun l => ⟨(hW l).1, (hW l).2.1⟩) hz α]
        _ = ∑ β : κ → Fin (g + 1), aeval y (∑ α, ξ α • polynomial_coefficient_product D g a W α β) *
              ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_zsmul, zsmul_eq_mul]
            ring
        _ = 0 := by simp only [hξ, map_zero, zero_mul, Finset.sum_const_zero]
    exact (mul_eq_zero.mp key).resolve_left hP

end w_arith.V.EffectiveForm_1.Pol_100
