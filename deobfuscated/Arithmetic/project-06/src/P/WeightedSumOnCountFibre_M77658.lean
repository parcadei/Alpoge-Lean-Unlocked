import P.ExistsValuationAdaptedCoordinates_M37040
import P.HouseLeExpHeight_M84576

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial D.ArithmeticCoordinateBounds
open translated_modular_norm (lie_hom_of_commutator)

namespace number_field_ideal_factorization
section
variable {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]}

def weighted_sum_on_count_fibre (a N : ℕ) (G : R[X][X]) (x w : R) (i : ℕ) : R :=
  ∑ j ∈ (G.coeff i).support, (G.coeff i).coeff j * x ^ j * w ^ (2 * N * (a * N - a * i - j))

theorem period_quadratic_lattice_bound (hG : ValuativeRankOneBounds a N G) {i j : ℕ} (hi : i ≤ N) (hj : j ∈ (G.coeff i).support) :
    ∃ r, a * N = a * i + j + r := by
  have h := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have h2 := Nat.mul_le_mul_left a hi
  rw [Nat.mul_sub] at h
  exact ⟨a * N - a * i - j, by omega⟩

theorem ternary_polynomial_expansion (hG : ValuativeRankOneBounds a N G) (m0 : R) : lie_representation_of_adjoint_generation a N G m0 0 = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  show MvPolynomial.rename _ (ternary_polynomial_lift a N G) = _
  rw [ternary_polynomial_lift, sum_over_range _ (by simp), hG.deg]
  simp [sum_def]

theorem eval_eq_sum_weighted_fibres (hG : ValuativeRankOneBounds a N G) (m0 x y w u1 mem_subfield_of_algebraic_sequence : R) :
    MvPolynomial.eval ![x, y, w, u1, mem_subfield_of_algebraic_sequence] (lie_representation_of_adjoint_generation a N G m0 0) = ∑ i ∈ Finset.range (N + 1), weighted_sum_on_count_fibre a N G x w i * y ^ i := by
  rw [ternary_polynomial_expansion hG]
  simp only [weighted_sum_on_count_fibre, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_right_comm]

theorem top_weighted_fibre_eq_one [Nontrivial R] (hG : ValuativeRankOneBounds a N G) (x w : R) : weighted_sum_on_count_fibre a N G x w N = 1 := by
  have h : G.coeff N = C 1 := hG.deg ▸ hG.monic.coeff_natDegree
  rw [weighted_sum_on_count_fibre, h, support_C one_ne_zero]
  simp

theorem elliptic_relation_descent (hG : ValuativeRankOneBounds a N G) (i : ℕ) : (((G.coeff i).support.card : ℕ) : ℝ) ≤ a * N + 1 := by
  have h := (card_supp_le_succ_natDegree (G.coeff i)).trans
    (Nat.succ_le_succ ((hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))))
  exact_mod_cast h
end

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]}

theorem coordinate_derivative_of_simple_root (hG : ValuativeRankOneBounds a N G) {s t : F} {x w : 𝓞 F} (h : D.aeval_section_eq_inv_smul (up G) t s = 0) (hx : (x : F) = t * (w : F) ^ (2 * N)) :
    ∑ i ∈ Finset.range (N + 1), algebraMap (𝓞 F) F (weighted_sum_on_count_fibre a N G x w i) * (s * (w : F) ^ (2 * N * a)) ^ i = 0 := by
  rw [D.aeval_section_eq_inv_smul, eval_map, eval₂_eq_sum_range, hG.deg, eval_finset_sum] at h
  rw [← mul_zero ((w : F) ^ (2 * N * (a * N))), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_pow, eval_C, coe_mapRingHom, eval_map, eval₂_eq_sum, sum_def, weighted_sum_on_count_fibre, map_sum, Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨r, hr⟩ := period_quadratic_lattice_bound hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
  rw [map_mul, map_mul, map_pow, map_pow, show a * N - a * i - j = r by omega, hr,
    show algebraMap (𝓞 F) F x = _ from hx, show algebraMap (𝓞 F) F w = (w : F) from rfl]
  ring

theorem weighted_fibre_house_bound (hG : ValuativeRankOneBounds a N G) {Λ L : ℝ} (hB : has_normalized_inverse_data G Λ) {x w : 𝓞 F} (hx : lie_hom_of_commutator x ≤ L) (hw : 2 * N * lie_hom_of_commutator w ≤ L)
    {i : ℕ} (hi : i ≤ N) :
    house ((weighted_sum_on_count_fibre a N G x w i : 𝓞 F) : F) ≤ (a * N + 1) * (Real.exp Λ * (Real.exp L ^ a) ^ (N - i)) := by
  refine (house_sum_le_card_mul _ _ fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (elliptic_relation_descent hG i) (by positivity))
  obtain ⟨r, hr⟩ := period_quadratic_lattice_bound hG hi hj
  have h1 : house ((w : F) ^ (2 * N)) ≤ Real.exp L := by
    rw [house_pow]
    refine (pow_le_pow_left₀ (house_nonneg _) (house_le_exp_height w) _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by exact_mod_cast hw)
  rw [show a * N - a * i - j = r by omega, ← pow_mul, Nat.mul_sub, show a * N - a * i = j + r by omega, pow_add,
    pow_mul, ← mul_assoc]
  push_cast
  refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans (mul_le_mul
    ((house_le_exp_height _).trans (Real.exp_le_exp.2 (hB i j))) ?_ (house_nonneg _) (by positivity))) ?_
    (house_nonneg _) (by positivity)) <;> rw [house_pow]
  · exact pow_le_pow_left₀ (house_nonneg _) ((house_le_exp_height x).trans (Real.exp_le_exp.2 hx)) _
  · exact pow_le_pow_left₀ (house_nonneg _) h1 _

theorem house_monomial_coeff_le (k : 𝓞 F) (d μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.monomial d k).coeff μ : 𝓞 F) : F) ≤ house (k : F) := by
  classical
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact le_rfl
  · simp [NumberField.house]

end number_field_ideal_factorization

open number_field_ideal_factorization in
theorem number_field_ideal_factorization_holds : number_field_ideal_factorization := by
  intro a N F _ _ G s t x w u1 mem_subfield_of_algebraic_sequence m0 Λ L ha hN hG hB exists_ad_nilpotent_eigenvector_of_row_pairings hx hm hxL h_le_1649 h_mem_286
  have hΛ : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) h_mem_286
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) hxL
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by linarith) ha'
  have hb : (N : ℝ) + a * N ≤ exists_valuation_adapted_coordinates a N 1 := by unfold exists_valuation_adapted_coordinates; push_cast; nlinarith
  have hc : ((N : ℝ) + 1) * (a * N + 1) ≤ Real.exp (exists_valuation_adapted_coordinates a N 1) := by
    refine le_trans ?_ (Real.exp_le_exp.2 hb)
    rw [Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _) (by positivity) (by positivity)
  have hE := Real.one_le_exp hΛ
  have scaled_root_bound := coordinate_derivative_of_simple_root hG exists_ad_nilpotent_eigenvector_of_row_pairings hx
  have h_loc_21052 := scaled_root_bound
  rw [Finset.sum_range_succ, top_weighted_fibre_eq_one hG, map_one, one_mul, add_comm] at h_loc_21052
  have hint : IsIntegral (𝓞 F) (s * (w : F) ^ (2 * N * a)) := by
    refine ⟨X ^ N + ∑ i : Fin N, C (weighted_sum_on_count_fibre a N G x w i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [Finset.sum_range] at h_loc_21052
    simpa [eval₂_finset_sum] using h_loc_21052
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy] at scaled_root_bound h_loc_21052
  refine ⟨y, generator_bound_of_house_le _ (by nlinarith) ?_, Fin.forall_fin_two.2 ⟨⟨?_, fun μ => ?_, ?_⟩, ?_, fun μ => ?_, ?_⟩⟩
  · refine w_arith.F.NumberFieldIntegers_1.log_height_le_finrank_mul _ (by positivity) fun φ => ?_
    have hφ := congrArg φ h_loc_21052
    simp only [map_add, map_sum, map_zero, map_mul, map_pow] at hφ
    refine (norm_root_le_degree_mul (μ := (a * N + 1) * Real.exp Λ * Real.exp L ^ a) (by omega) (by positivity) _ _
      (fun i hi => ?_) hφ).trans ?_
    · refine (w_arith.F.NumberFieldIntegers_1.padic_inv_norm_le_of_dvd _ φ).trans ((weighted_fibre_house_bound hG hB hxL h_le_1649 hi.le).trans ?_)
      rw [mul_pow _ (_ ^ a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by nlinarith) (by omega)) (by positivity)
    · rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have : 0 ≤ Real.exp L ^ a * Real.exp Λ := by positivity
      nlinarith
  · rw [ternary_polynomial_expansion hG]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    obtain ⟨r, hr⟩ := period_quadratic_lattice_bound hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
    refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_right ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)) _).trans ?_)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    rw [show a * N - a * i - j = r by omega, show 2 * a * N ^ 2 = 2 * N * (a * N) by ring, hr]
    nlinarith [Nat.le_mul_of_pos_left i ha]
  · refine generator_bound_of_house_le _ (by linarith) ?_
    rw [ternary_polynomial_expansion hG, MvPolynomial.coeff_sum]
    refine (house_sum_le_card_mul (B := (a * N + 1) * Real.exp Λ) _ _ fun i _ => ?_).trans ?_
    · rw [MvPolynomial.coeff_sum]
      refine (house_sum_le_card_mul _ _ fun j _ => ?_).trans (mul_le_mul_of_nonneg_right (elliptic_relation_descent hG i) (by positivity))
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one]
      exact (house_monomial_coeff_le _ _ _).trans ((house_le_exp_height _).trans (Real.exp_le_exp.2 (hB i j)))
    · rw [Finset.card_range, Real.exp_add]
      push_cast
      nlinarith
  · apply IsFractionRing.injective (𝓞 F) F
    rw [eval_eq_sum_weighted_fibres hG, map_zero, ← scaled_root_bound]
    simp only [map_sum, map_mul, map_pow]
  · have h2 : 2 ≤ 2 * a * N ^ 2 := by nlinarith [Nat.mul_le_mul ha (Nat.one_le_pow 2 N (by omega))]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ ?_)) ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    all_goals
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
  · have h_loc_18094 : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
    have h_loc_12064 : ∀ i j : Fin 5,
        house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
      intro i j
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      exact (house_monomial_coeff_le _ _ _).trans h_loc_18094.le
    have hC := (house_monomial_coeff_le m0 0 μ).trans ((house_le_exp_height _).trans (Real.exp_le_exp.2 h_mem_286))
    refine generator_bound_of_house_le _ (by linarith) ?_
    show house (((MvPolynomial.monomial 0 m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤ _
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, Real.exp_add]
    push_cast
    refine ((house_sub_le_2 _ _).trans (add_le_add ((house_sub_le_2 _ _).trans (add_le_add hC (h_loc_12064 3 0)))
      (h_loc_12064 4 2))).trans ?_
    have : 3 ≤ Real.exp (exists_valuation_adapted_coordinates a N 1) := by linarith [Real.add_one_le_exp (exists_valuation_adapted_coordinates a N 1)]
    nlinarith
  · simp [lie_representation_of_adjoint_generation, hm]

end w_arith.IntegralPoints_1
