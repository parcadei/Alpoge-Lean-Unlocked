import Mathlib
import P.PolynomialAtlasHypotheses_M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology Polynomial

noncomputable section

theorem eventually_eq_of_germ_eq_1 (f : Pol_101) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : period_function_space) = (f : period_function_space)) :
    fif_100 f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [period_function_coe_eq, h])

theorem atlas_add_eventually (f g : Pol_101) : fif_100 (f + g) =ᶠ[𝓝 0] fif_100 f + fif_100 g :=
  eventually_eq_of_germ_eq_1 _ _ (by rw [Germ.coe_add, period_function_coe_eq, period_function_coe_eq]; rfl)

theorem germ_mul_eventually (f g : Pol_101) : fif_100 (f * g) =ᶠ[𝓝 0] fif_100 f * fif_100 g :=
  eventually_eq_of_germ_eq_1 _ _ (by rw [Germ.coe_mul, period_function_coe_eq, period_function_coe_eq]; rfl)

theorem germ_pow_eventually (f : Pol_101) (k : ℕ) : fif_100 (f ^ k) =ᶠ[𝓝 0] fif_100 f ^ k :=
  eventually_eq_of_germ_eq_1 _ _ (by rw [Germ.coe_pow, period_function_coe_eq]; exact (SubmonoidClass.coe_pow f k).symm)

theorem atlas_const_eventually (c : ℂ) : fif_100 (Pol_101.const c) =ᶠ[𝓝 0] fun _ => c := eventually_eq_of_germ_eq_1 _ _ rfl

theorem eventually_zero_at_origin : fif_100 (0 : Pol_101) =ᶠ[𝓝 0] 0 := eventually_eq_of_germ_eq_1 _ _ rfl

theorem atlas_sum_eventually {ι : Type*} (s : Finset ι) (f : ι → Pol_101) :
    fif_100 (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, fif_100 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eventually_zero_at_origin
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (atlas_add_eventually _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def exists_weighted_homogeneous_monic_relation (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem coeff_nat_degree_le_weight (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ exists_weighted_homogeneous_monic_relation G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def corrected_block_apply (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem corrected_block_eq_scaled_eval (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    corrected_block_apply p D a b = b ^ D * p.eval (a / b) := by
  rw [corrected_block_apply, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def combine_polynomial_atlases (p : Polynomial ℂ) (D : ℕ) (A B : Pol_101) : Pol_101 :=
  ∑ l ∈ Finset.range (D + 1), Pol_101.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem germ_block_evaluation (p : Polynomial ℂ) (D : ℕ) (A B : Pol_101) :
    fif_100 (combine_polynomial_atlases p D A B) =ᶠ[𝓝 0] fun t => corrected_block_apply p D (fif_100 A t) (fif_100 B t) := by
  have h_loc_5629 : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), fif_100 (Pol_101.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * fif_100 A t ^ l * fif_100 B t ^ (D - l) := by
    intro l _
    filter_upwards [germ_mul_eventually (Pol_101.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      germ_mul_eventually (Pol_101.const (p.coeff l)) (A ^ l), atlas_const_eventually (p.coeff l), germ_pow_eventually A l,
      germ_pow_eventually B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [atlas_sum_eventually (Finset.range (D + 1))
      (fun l => Pol_101.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 h_loc_5629] with t h1 h2
  rw [combine_polynomial_atlases, h1, Finset.sum_apply, corrected_block_apply]
  exact Finset.sum_congr rfl h2

def induced_element_map (G : Polynomial (Polynomial ℂ)) (A B : Pol_101) : Polynomial Pol_101 :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (combine_polynomial_atlases (G.coeff j) (exists_weighted_homogeneous_monic_relation G) A B) * X ^ j

theorem coeff_element_map (G : Polynomial (Polynomial ℂ)) (A B : Pol_101) (j : ℕ) :
    (induced_element_map G A B).coeff j = if j ≤ G.natDegree then combine_polynomial_atlases (G.coeff j) (exists_weighted_homogeneous_monic_relation G) A B else 0 := by
  simp only [induced_element_map, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem nat_degree_induced_map_le (G : Polynomial (Polynomial ℂ)) (A B : Pol_101) :
    (induced_element_map G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_element_map, if_neg (not_le.mpr hN)]

def polynomial_witness_bound (A B : Pol_101) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), fif_100 B t ≠ 0 ∧ p.eval (fif_100 A t / fif_100 B t) ≠ 0

theorem combine_atlases_ne_zero {A B : Pol_101} (h_loc_9999 : polynomial_witness_bound A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : combine_polynomial_atlases p D A B ≠ 0 := by
  intro h0
  have h1 := germ_block_evaluation p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, exi_115⟩, h2⟩ := ((h_loc_9999 p hp).and_eventually (h1.symm.trans eventually_zero_at_origin)).exists
  simp only [Pi.zero_apply] at h2
  rw [corrected_block_eq_scaled_eval p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) exi_115 h2

theorem induced_map_ne_zero {A B : Pol_101} (h_loc_9999 : polynomial_witness_bound A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    induced_element_map G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [coeff_element_map, le_refl, if_true, coeff_zero] at h1
  exact combine_atlases_ne_zero h_loc_9999 (leadingCoeff_ne_zero.mpr hG) (coeff_nat_degree_le_weight G _) h1

theorem is_root_induced_map_of_eval_zero (G : Polynomial (Polynomial ℂ)) (A B : Pol_101) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, fif_100 B t ≠ 0 → x = fif_100 A t / fif_100 B t → evalEval x y G = 0 →
      (aeval_pi_1 (induced_element_map G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      fif_100 ((induced_element_map G A B).coeff j) t = corrected_block_apply (G.coeff j) (exists_weighted_homogeneous_monic_relation G) (fif_100 A t) (fif_100 B t) := by
    intro j hj
    rw [coeff_element_map, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact germ_block_evaluation _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, eventually_zero_at_origin] with t h1 h0 x y hb hx hG
  have h_loc_10630 := nat_degree_induced_map_le G A B
  have e1 : (aeval_pi_1 (induced_element_map G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), fif_100 ((induced_element_map G A B).coeff j) t * y ^ j := by
    rw [aeval_pi_1, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h_loc_10630)) ?_
    intro j _ hj
    have : (induced_element_map G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (aeval_pi_1 (induced_element_map G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have spe_100 : ∑ j ∈ Finset.range (G.natDegree + 1),
      corrected_block_apply (G.coeff j) (exists_weighted_homogeneous_monic_relation G) (fif_100 A t) (fif_100 B t) * y ^ j = fif_100 B t ^ exists_weighted_homogeneous_monic_relation G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [corrected_block_eq_scaled_eval _ _ (coeff_nat_degree_le_weight G j) _ _ hb, hx]
    ring
  rw [spe_100, hG, mul_zero]

end

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1
