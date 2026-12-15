module
public import P.LieRepresentationOfAdjointGeneration_M73428

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.Alg_101
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem variable_mem_weighted_polynomial_filtration {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def binary_witt_lift : WittCoordinateLift p (Fin 2) (Pol_101 K (seven_component_weight (m + 1))) := ![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 2, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 3]

variable (p K m) in
def weight_pairing_of_twisted_conjugacy : WittCoordinateLift p (Fin 2) (Pol_101 K (seven_component_weight (m + 1))) :=
  ![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 0 - exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 2, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 1 - exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 3]

theorem witt_coefficient_sub {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {g : ℤ} {a b : WittVector p S} (ha : MultivariatePolynomial_2.witt_coefficient_condition Φ g m a)
    (hb : MultivariatePolynomial_2.witt_coefficient_condition Φ g m b) : MultivariatePolynomial_2.witt_coefficient_condition Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exi_106

theorem universal_support_bound_1 {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ K (m + 1) T) 1 m (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l) := by
  intro j hj
  have hd : seven_component_weight (m + 1) l = m + 1 := ite_eq_right hl
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, show j < seven_component_weight (m + 1) l by omega, ↓reduceDIte]
  exact variable_mem_weighted_polynomial_filtration _ _ (by simp [weighted_monomial_index, h, hd])

theorem universal_support_bound {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ K (m + 1) T) 0 m (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l) := by
  intro j _
  by_cases hj : j < seven_component_weight (m + 1) l
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact variable_mem_weighted_polynomial_filtration _ _ (by simp [weighted_monomial_index, h])
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem witt_lift_constant_map {y : WittCoordinateLift p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration _ K (m + 1) Finset.univ y) (-1) m
      (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l - WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) y l) := by
  intro j hj
  have hd : seven_component_weight (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (trdeg_of_independent_coordinate_polynomials (seven_component_weight (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) y l) = WittCoordinateLift.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [WittCoordinateLift.map, WittVector.map_coeff]; exact (trdeg_of_independent_coordinate_polynomials _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (exists_universal_support_polynomial p _ K l)).coeff i =
      ((WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) y + exists_universal_support_polynomial p (seven_component_weight (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, show i < seven_component_weight (m + 1) l by omega, ↓reduceDIte]
      exact ev_variable _ _
  have hc : τ ((exists_universal_support_polynomial p _ K l - WittCoordinateLift.map C y l).coeff j) = (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.mp ?_ j hj
    rw [map_sub, MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, show j < seven_component_weight (m + 1) l by omega, ↓reduceDIte]
  exact variable_mem_weighted_polynomial_filtration _ _ (by simp [weighted_monomial_index, hd])

theorem witt_coordinate_filtration_bound (l : Fin 2) : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ K (m + 1) Finset.univ) 1 m (binary_witt_lift p K m l) := by
  fin_cases l
  exacts [universal_support_bound_1 (l := 2) (by decide) (Finset.mem_univ _),
    universal_support_bound_1 (l := 3) (by decide) (Finset.mem_univ _)]

theorem witt_coefficient_filtration_condition {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ K (m + 1) T) 0 m (binary_witt_lift p K m l) := by
  fin_cases l
  exacts [universal_support_bound (l := 2) h2, universal_support_bound (l := 3) h3]

theorem weight_pairing_filtration_bound (l : Fin 2) : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ K (m + 1) Finset.univ) 1 m (weight_pairing_of_twisted_conjugacy p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    witt_coefficient_sub (universal_support_bound_1 (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (MultivariatePolynomial_2.witt_coefficient_condition.mono (MultivariatePolynomial_2.monotone_weight_filtration _) (universal_support_bound_1 hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem weight_pairing_restricted_filtration_bound (l : Fin 2) : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ K (m + 1) {4, 5, 6}) 0 m (weight_pairing_of_twisted_conjugacy p K m l) := by
  fin_cases l
  exacts [witt_coefficient_sub (universal_support_bound (l := 0) (by decide)) (universal_support_bound (l := 2) (by decide)),
    witt_coefficient_sub (universal_support_bound (l := 1) (by decide)) (universal_support_bound (l := 3) (by decide))]

theorem weight_pairing_shifted_filtration_bound {y : WittCoordinateLift p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration _ K (m + 1) Finset.univ y) (-1) m (weight_pairing_of_twisted_conjugacy p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration _ K (m + 1) Finset.univ y) (-1) m (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K a - exists_universal_support_polynomial p _ K b) := by
    have e : exists_universal_support_polynomial p (seven_component_weight (m + 1)) K a - exists_universal_support_polynomial p _ K b =
        (exists_universal_support_polynomial p _ K a - WittCoordinateLift.map C y a) - (exists_universal_support_polynomial p _ K b - WittCoordinateLift.map C y b) := by
      simp only [WittCoordinateLift.map, hab]; ring
    rw [e]; exact witt_coefficient_sub (witt_lift_constant_map ha) (witt_lift_constant_map hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem eval_monomial_mem_filtered_submodule (v : Fin 3) {θ : ℝ} {I : Mat_100 (exponent_vector 2 (m + 1))} (hI : θ < finrank_adjoin_le_card_of_galois_labels p 1 I) :
    ev K _ (weight_pairing_of_twisted_conjugacy p K m) (monomial I 1) ∈ weighted_component_submodule p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact adjoint_span_bound seven_component_weight_bound (weight_pairing_shifted_filtration_bound (y := integer_witt_lift p K (pair_coordinate_lift v z)) rfl rfl) hI

theorem eval_weight_pairing_factorization (A : Pol_101 K (exponent_vector 2 (m + 1))) :
    exists_map_of_aeval_eq_zero_iff p K m A = ∑ I ∈ (eventually_distance_bound_of_rationality p _ K A).support,
      ev K _ (binary_witt_lift p K m) (D p K I A) * ev K _ (weight_pairing_of_twisted_conjugacy p K m) (monomial I 1) := by
  have e : (![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 0, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 1] : WittCoordinateLift p (Fin 2) (Pol_101 K (seven_component_weight (m + 1)))) =
      binary_witt_lift p K m + weight_pairing_of_twisted_conjugacy p K m := by
    funext l; fin_cases l <;> simp [binary_witt_lift, weight_pairing_of_twisted_conjugacy]
  show ev K _ ![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 0, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 1] A = _
  rw [e]
  exact exists_eval_sub_eq_sum _ _ _ subset_rfl

theorem weight_filtration_mul_1 (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (Pol_101 K (seven_component_weight (m + 1)))} {P A : Pol_101 K (exponent_vector 2 (m + 1))}
    (hP : P ∈ weight_filtration_1 p _ K 1 μ) (hA : A ∈ weight_filtration_1 p _ K 1 γ)
    (hK : ∀ R, R ∈ weight_filtration_1 p _ K 1 (γ + θ) → R ∈ weight_filtration p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {4, 5, 6}) θ →
      R ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0, 1}) (4 * θ) → exists_map_of_aeval_eq_zero_iff p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : Pol_101 K (seven_component_weight (m + 1))} (hQ : Q ∈ weight_filtration p _ K 1 θ) :
    exists_map_of_aeval_eq_zero_iff p K m (P * A) * Q ∈ 𝒦 ⊔ (weighted_component_submodule p K m v (3 * θ) ⊓ uniform_projective_property p _ K N) := by
  rw [map_mul, mul_assoc, eval_weight_pairing_factorization A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := finrank_adjoin_le_card_of_galois_labels p 1 I
  set E := ev K _ (binary_witt_lift p K m) (D p K I A)
  set H := ev K _ (weight_pairing_of_twisted_conjugacy p K m) (monomial I 1)
  have hD := derivative_mem_weight_filtration_2 I hA
  have hE : E ∈ weight_filtration_1 p _ K 1 (γ - d) := by
    simpa only [univ_coefficient_eq_one, Int.cast_one, one_mul] using witt_coefficient_weight_bound seven_component_weight_bound zero_le_one witt_coordinate_filtration_bound hD
  have hI1 : (monomial I 1 : Pol_101 K (exponent_vector 2 (m + 1))) ∈ weight_filtration_1 p _ K 1 d := mem_iff_support_weight_le.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ weight_filtration_1 p _ K 1 d := by
    simpa only [univ_coefficient_eq_one, Int.cast_one, one_mul] using witt_coefficient_weight_bound seven_component_weight_bound zero_le_one weight_pairing_filtration_bound hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show exists_map_of_aeval_eq_zero_iff p K m P * (E * H * Q) = H * (exists_map_of_aeval_eq_zero_iff p K m P * E * Q) by ring]
      exact mul_mem_weighted_piece (eval_monomial_mem_filtered_submodule v hI) _
    · exact mem_weight_filtration_of_le_of_le (fun _ => le_rfl) (by linarith)
        (mul_mem_weight_filtration_of_mixed_mem (initial_term_mem_weight_filtration_1 hP) (mul_mem_weight_filtration_of_mixed_mem (mul_mem_weight_filtration_add_2 hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact meb_100 (fun _ => le_rfl) (by linarith) (mem_relaxed_weight_filtration (mul_mem_weight_filtration_of_mixed_mem (mul_mem_weight_filtration_add_2 hE hH) hQ))
    · have := mul_mem_weight_filtration_of_mixed_mem (mul_mem_weight_filtration_add_2 (witt_coefficient_weight_bound seven_component_weight_bound le_rfl (witt_coefficient_filtration_condition (by decide) (by decide)) hD)
        (witt_coefficient_weight_bound seven_component_weight_bound le_rfl weight_pairing_restricted_filtration_bound hI1)) (mem_weight_filtration_of_le_of_le (coefficient_valuation_le_one {4, 5, 6}) le_rfl hQ)
      exact mem_weight_filtration_of_le_of_le (fun _ => le_rfl) (by simp) this
    · have := mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (witt_coefficient_weight_bound (T := {0, 1}) seven_component_weight_bound le_rfl (witt_coefficient_filtration_condition (by decide) (by decide)) hD)
        (meb_100 (coefficient_valuation_le_one {0, 1}) le_rfl hH)) (mem_relaxed_weight_filtration (mem_weight_filtration_of_le_of_le (coefficient_valuation_le_one {0, 1}) le_rfl hQ))
      exact meb_100 (fun _ => le_rfl) (by push_cast; linarith) this

end Ari_102.Pri_101.PolynomialElimination_2.Alg_101
