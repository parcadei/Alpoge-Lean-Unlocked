import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph)

namespace PolynomialValues_2

section h_arg_7067
variable {F : Type} [Field F] [NumberField F]

theorem vanishes_of_house_le_one {x : 𝓞 F} (hx : house (x : F) ≤ 1) : lie_hom_of_commutator x = 0 := by
  simp [lie_hom_of_commutator, max_eq_left hx]

theorem height_sign_eq_zero {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : lie_hom_of_commutator x = 0 := by
  apply vanishes_of_house_le_one
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem integer_ring_measure_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)

end h_arg_7067

section Weights
variable {ι : Type}

theorem lift_le_mul_sq (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer packing_parameter_bound_1
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem weight_le_max_mul_degree (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section filtration_extension_condition
variable {ι : Type} {s : ℕ}

def paired_exponent (a : ι →₀ ℕ) (e : ℕ) : augmented_variable_index ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s) e

theorem paired_exponent_inl (a : ι →₀ ℕ) (e : ℕ) (l : ι) : paired_exponent (s := s) a e (Sum.inl l) = a l := by
  simp [paired_exponent, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, aeval_sum_eq_zero_iff]

theorem paired_exponent_restriction (a : ι →₀ ℕ) (e : ℕ) :
    ((paired_exponent (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold paired_exponent
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem paired_exponent_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : paired_exponent (s := s) a (E - Finsupp.weight w a) = paired_exponent (s := s) b (E - Finsupp.weight w b)) : a = b := by
  ext l
  rw [← paired_exponent_inl (s := s) a (E - Finsupp.weight w a) l, h, paired_exponent_inl]

theorem weighted_homogenization_coeff {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) (b : augmented_variable_index ι Unit s →₀ ℕ) :
    (weighted_homogenization (s := s) w E U).coeff b = 0 ∨ ∃ a, (weighted_homogenization (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (weighted_homogenization (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if paired_exponent (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold weighted_homogenization
    rw [coeff_sum]
    simp only [coeff_monomial, paired_exponent]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, paired_exponent (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ eva_108 => by
      rw [ite_eq_right_iff]
      intro h'
      exact (eva_108 (paired_exponent_injective w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem weighted_homogenization_degree_bound {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (weighted_homogenization (s := s) w E U).totalDegree ≤ D + E := by
  unfold weighted_homogenization
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((paired_exponent (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [paired_exponent_restriction]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end filtration_extension_condition


section Small
variable {σ R : Type} [CommRing R]

theorem total_degree_x_le_one (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem total_degree_mul_vars_le_two (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (total_degree_x_le_one a) (total_degree_x_le_one b))

theorem mul_vars_eq_monomial (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem product_relation_coeff_trichotomy (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨ (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have eva_108 : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [mul_vars_eq_monomial, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) eva_108
  · simp
  · simp
  · simp

theorem bezout_relation_coeff_trichotomy (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [mul_vars_eq_monomial, mul_vars_eq_monomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial, coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 spe_100 spe_100 e2 spe_100 spe_100
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans spe_100.symm) h1
  · simp
  · exact absurd (e2.trans spe_100.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem height_condition_of_sign_coeffs (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (blo_104 : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) : integral_polynomial_height_condition K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [height_sign_eq_zero (hc m), mul_zero]
  exact blo_104

end Slow

theorem polynomial_growth_le_mul_fifth_pow (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ trace_projected_ad_mul_ad k := by
  unfold trace_projected_ad_mul_ad
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end PolynomialValues_2

open PolynomialValues_2 in
theorem number_field_variable_bound : relative_log_height_polynomial_condition := by
  intro F _ _ ι κ n s k hn hnk integral_transform_congruence Q' J ρ u τ blo_104 hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have aev_102 : (1 : ℝ) ≤ (diagonal_homeomorph k : ℝ) := by
    unfold diagonal_homeomorph
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (diagonal_homeomorph k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) blo_104.le
  have hK : 2 ≤ trace_projected_ad_mul_ad k := by
    unfold trace_projected_ad_mul_ad
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (weighted_homogenization (s := s) (exists_integral_lift_of_integer n k τ) (weighted_polynomial_index n k τ ρ i) (ρ i))
    have hE : weighted_polynomial_index n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold weighted_polynomial_index
      refine Finset.sup_le fun b hb => ?_
      exact (weight_le_max_mul_degree _ _ (lift_le_mul_sq n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(weighted_homogenization_degree_bound _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (polynomial_growth_le_mul_fifth_pow n k hk hnk)
    · rcases weighted_homogenization_coeff (s := s) (exists_integral_lift_of_integer n k τ) (weighted_polynomial_index n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, height_sign_eq_zero (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have one_sub_commutes_ad : (Q' : ℝ) ≤ integral_transform_congruence := by exact_mod_cast (by omega : Q' ≤ integral_transform_congruence)
        calc (Q' : ℝ) * lie_hom_of_commutator ((ρ i).coeff c) ≤ integral_transform_congruence * lie_hom_of_commutator ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right one_sub_commutes_ad (integer_ring_measure_nonneg _)
          _ ≤ J := (hρ i).2 c
          _ ≤ diagonal_homeomorph k * J := le_mul_of_one_le_left blo_104.le aev_102
  · fin_cases a
    · show integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (X (Sum.inl (u j)) - X (augmented_variable j f 0) * X (augmented_variable j f 1))
      refine height_condition_of_sign_coeffs _ _ _ _ hK hJ' ?_ (product_relation_coeff_trichotomy _ _ _ (by simp [augmented_variable]) (by simp [augmented_variable]))
      exact (totalDegree_sub _ _).trans (max_le ((total_degree_x_le_one _).trans (by norm_num))
        (total_degree_mul_vars_le_two _ _))
    · show integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1)
      refine height_condition_of_sign_coeffs _ _ _ _ hK hJ' ?_
        (bezout_relation_coeff_trichotomy _ _ _ _ (by simp [augmented_variable]) (by simp [augmented_variable]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (total_degree_mul_vars_le_two _ _) (total_degree_mul_vars_le_two _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
