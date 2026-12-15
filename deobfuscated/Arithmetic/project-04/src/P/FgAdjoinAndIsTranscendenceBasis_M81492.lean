module
public import P.MemWeightFiltrationMono_M01690
public import P.WeightSingle_M81211

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
open MvPolynomial MultivariatePolynomial_2

section mab_100
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} {a a' b b' : WittVector p S}

structure SquareCornerBounds (Φ : MultivariatePolynomial_2.Mri_100 S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : witt_coefficient_condition Φ 0 m b
  diff : witt_coefficient_condition Φ (-1) m (a - b)

theorem SquareCornerBounds.left (hm : Monotone Φ.F) (h : SquareCornerBounds Φ m a b) : witt_coefficient_condition Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem SquareCornerBounds.fg_adjoin_and_is_transcendence_basis (h : SquareCornerBounds Φ m a b) (h' : SquareCornerBounds Φ m a' b') : SquareCornerBounds Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.exi_106, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.exi_106

theorem SquareCornerBounds.mul (hm : Monotone Φ.F) (h : SquareCornerBounds Φ m a b) (h' : SquareCornerBounds Φ m a' b') : SquareCornerBounds Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).ideal_morphism_transport (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).ideal_morphism_transport (by simp)).add ((h.base.mul h'.diff).ideal_morphism_transport (by simp))

theorem SquareCornerBounds.pow (hm : Monotone Φ.F) (h : SquareCornerBounds Φ m a b) (e : ℕ) : SquareCornerBounds Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using witt_coefficient_condition.tendsto_of_flat_valuation_transfer, by simpa using witt_coefficient_condition.exists_bounded_local_ideal_expansion⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end mab_100

def exists_bounded_integral_realization (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def norm_bound_operator_action : Fin 2 → Fin 7 := ![0, 1]

theorem right_coordinate_ne_zero (v k : Fin 3) : exists_bounded_integral_realization v k ≠ 6 := by revert v k; decide
theorem operator_index_ne_six (k : Fin 2) : norm_bound_operator_action k ≠ 6 := by revert k; decide
theorem mem_of_closed_of_elimination (v k : Fin 3) : exists_bounded_integral_realization v k ∈ tendsto_of_flat_valuation_transfer := by revert v k; decide
theorem block_index_mem (k : Fin 2) : norm_bound_operator_action k ∈ tendsto_of_flat_valuation_transfer := by revert k; decide

theorem seven_component_weight_of_ne_last {n : ℕ} {l : Fin 7} (h : l ≠ 6) : seven_component_weight n l = n := ite_eq_right h
theorem seven_component_weight_bound (m : ℕ) (l : Fin 7) : seven_component_weight (m + 1) l ≤ m + 1 := by unfold seven_component_weight; split_ifs <;> omega
theorem exponent_vector_eq_component_weight (n : ℕ) (v k : Fin 3) : exponent_vector 3 n k = seven_component_weight n (exists_bounded_integral_realization v k) := (seven_component_weight_of_ne_last (right_coordinate_ne_zero v k)).symm
theorem exponent_eq_block_weight (n : ℕ) (k : Fin 2) : exponent_vector 2 n k = seven_component_weight n (norm_bound_operator_action k) := (seven_component_weight_of_ne_last (operator_index_ne_six k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def exists_real_separating_element (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (exists_bounded_integral_realization v i)) (norm_bound_operator_action k)

theorem map_sig (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (norm_bound_operator_action k)) = sig v e (fun i => f (z i)) (norm_bound_operator_action k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, norm_bound_operator_action]

theorem map_separating_element (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (exists_real_separating_element v e w k) = exists_real_separating_element v e (fun l => f (w l)) k :=
  map_sig v e f _ k

theorem separating_element_sig (z : Fin 3 → A) (k : Fin 2) : exists_real_separating_element v e (sig v e z) k = sig v e z (norm_bound_operator_action k) := by
  have : (fun i => sig v e z (exists_bounded_integral_realization v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [exists_real_separating_element, this]
end ring

section adjoint_sub_eq_smul_imaginary_unit
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem signature_coeff_bound (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, witt_coefficient_condition Φ 1 m (z i)) (k : Fin 2) :
    witt_coefficient_condition Φ (e + 1 : ℕ) m (sig v e z (norm_bound_operator_action k)) := by
  have h0 : witt_coefficient_condition Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : witt_coefficient_condition Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).ideal_morphism_transport (by simp)
  have h2 : witt_coefficient_condition Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.exi_106
  fin_cases v <;> fin_cases k <;> assumption

theorem signature_preserves_corner_bounds (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, SquareCornerBounds Φ m (z i) (z' i)) (k : Fin 2) :
    SquareCornerBounds Φ m (sig v e z (norm_bound_operator_action k)) (sig v e z' (norm_bound_operator_action k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.fg_adjoin_and_is_transcendence_basis h0
  fin_cases v <;> fin_cases k <;> assumption
end adjoint_sub_eq_smul_imaginary_unit

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def weight_pairing_of_twisted_conjugacy : WittCoordinateLift p (Fin 2) (Pol_101 K (seven_component_weight (m + 1))) :=
  fun k => exists_universal_support_polynomial p (seven_component_weight (m + 1)) K (norm_bound_operator_action k) - exists_real_separating_element v e (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K) k

variable (K m) in
def transform_germ_unique : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] Pol_101 K (seven_component_weight (m + 1)) := rename (map_val_1 (exists_bounded_integral_realization v) (exponent_vector_eq_component_weight (m + 1) v))

theorem universal_polynomial_separation (Q : Pol_101 K (exponent_vector 2 (m + 1))) :
    transform_germ_unique K m v (ev K _ (joint_or_coordinate_function p K m v e) Q) = ev K _ (exists_real_separating_element v e (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K)) Q := by
  rw [map_coordinate_eval]
  congr 2
  funext k
  have hx : joint_or_coordinate_function p K m v e k = sig v e (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) (norm_bound_operator_action k) := by fin_cases k <;> rfl
  rw [WittCoordinateLift.map, hx, map_sig, exists_real_separating_element]
  congr 1
  funext i
  exact map_rename_universal_witt (exponent_vector_eq_component_weight (m + 1) v) i

theorem witt_coefficient_condition_of_variables {l : Fin 7} (hl : l ≠ 6) :
    witt_coefficient_condition (witt_coefficient_filtration p (seven_component_weight (m + 1)) K (m + 1) Finset.univ) 1 m (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l) := by
  simpa [seven_component_weight_of_ne_last hl] using witt_coeff_universal_support (p := p) (dep := seven_component_weight (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem universal_coordinate_separation (k : Fin 2) : witt_coefficient_condition (witt_coefficient_filtration p (seven_component_weight (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (exists_real_separating_element v e (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K) k) :=
  signature_coeff_bound v e polynomial_filtration_monotone_2 (fun i => witt_coefficient_condition_of_variables (right_coordinate_ne_zero v i)) k

theorem universal_weight_coeff_bound (k : Fin 2) :
    witt_coefficient_condition (witt_coefficient_filtration p (seven_component_weight (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (weight_pairing_of_twisted_conjugacy p K m v e k) := by
  rw [weight_pairing_of_twisted_conjugacy, sub_eq_add_neg]
  exact ((witt_coefficient_condition_of_variables (operator_index_ne_six k)).mono polynomial_filtration_monotone_2 (by omega)).add (universal_coordinate_separation v e k).exi_106

theorem witt_lift_map_constant (y : WittCoordinateLift p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ tendsto_of_flat_valuation_transfer) :
    SquareCornerBounds (witt_complexity_filtration (seven_component_weight (m + 1)) K (m + 1) tendsto_of_flat_valuation_transfer y) m (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K l)
      (WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) y l) := by
  refine ⟨witt_coefficient_condition.algebraic_relation_of_cofinite_specializations (algebra_map_mem_witt_filtration_zero_1 y) (y l), ?_⟩
  simpa [seven_component_weight_of_ne_last hl, hl'] using witt_coordinate_difference (dep := seven_component_weight (m + 1)) (n := m + 1) tendsto_of_flat_valuation_transfer y l (m := m)
    (by rw [seven_component_weight_of_ne_last hl]; omega)

theorem integral_weight_coeff_bound (z : Fin 3 → ℤ) (k : Fin 2) :
    witt_coefficient_condition (witt_complexity_filtration (seven_component_weight (m + 1)) K (m + 1) tendsto_of_flat_valuation_transfer (integer_witt_lift p K (sig v e z))) (-1) m (weight_pairing_of_twisted_conjugacy p K m v e k) := by
  set y := integer_witt_lift p K (sig v e z) with hy
  have h1 := witt_lift_map_constant (m := m) y (operator_index_ne_six k) (block_index_mem k)
  have h2 := signature_preserves_corner_bounds v e (witt_filtration_monotone_2 y) (fun i => witt_lift_map_constant (m := m) y (right_coordinate_ne_zero v i) (mem_of_closed_of_elimination v i)) k
  have h3 := (h1.fg_adjoin_and_is_transcendence_basis h2).diff
  have h4 : exists_real_separating_element v e (WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) y) k = WittCoordinateLift.map (C : K →+* Pol_101 K (seven_component_weight (m + 1))) y (norm_bound_operator_action k) := by
    rw [hy, WittCoordinateLift.map_integer_witt_lift]
    have := map_separating_element v e (Int.castRingHom (WittVector p (Pol_101 K (seven_component_weight (m + 1))))) (sig v e z) k
    rw [separating_element_sig] at this
    exact this.symm
  rw [exists_real_separating_element] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem eval_universal_support (P : Pol_101 K (exponent_vector 2 (m + 1))) :
    ev K _ (fun k => exists_universal_support_polynomial p (seven_component_weight (m + 1)) K (norm_bound_operator_action k)) P = ∑ I ∈ (eventually_distance_bound_of_rationality p _ K P).support,
      transform_germ_unique K m v (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P)) * ev K _ (weight_pairing_of_twisted_conjugacy p K m v e) (monomial I 1) := by
  have : (fun k => exists_universal_support_polynomial p (seven_component_weight (m + 1)) K (norm_bound_operator_action k)) = exists_real_separating_element v e (exists_universal_support_polynomial p (seven_component_weight (m + 1)) K) + weight_pairing_of_twisted_conjugacy p K m v e := by
    funext k; simp [weight_pairing_of_twisted_conjugacy]
  rw [this, exists_eval_sub_eq_sum _ _ P subset_rfl]
  simp only [universal_polynomial_separation]

theorem weighted_substitution_bound {P : Pol_101 K (exponent_vector 2 (m + 1))} {δ : ℝ} (hδ : P ∈ weight_filtration_1 p _ K 1 δ) (I : Mat_100 (exponent_vector 2 (m + 1))) :
    transform_germ_unique K m v (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P)) * ev K _ (weight_pairing_of_twisted_conjugacy p K m v e) (monomial I 1) ∈
      weight_filtration_1 p (seven_component_weight (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := witt_coefficient_weight_bound (seven_component_weight_bound m) (universal_coordinate_separation v e) (derivative_mem_weight_filtration_2 I hδ)
  have hI : (monomial I 1 : Pol_101 K (exponent_vector 2 (m + 1))) ∈ weight_filtration_1 p _ K 1 (finrank_adjoin_le_card_of_galois_labels p 1 I) :=
    mem_iff_support_weight_le.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := witt_coefficient_weight_bound (seven_component_weight_bound m) (universal_weight_coeff_bound v e) hI
  rw [universal_polynomial_separation]
  convert mul_mem_weight_filtration_add_2 h1 h2 using 2
  push_cast; ring

theorem eval_zero_of_weight_gap (z : Fin 3 → ℤ) {θ : ℝ} {I : Mat_100 (exponent_vector 2 (m + 1))} (hI : θ < finrank_adjoin_le_card_of_galois_labels p 1 I) :
    ev K _ (weight_pairing_of_twisted_conjugacy p K m v e) (monomial I 1) ∈ weight_filtration_submodule _ K (integer_witt_lift p K (sig v e z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ :=
  mem_filtration_of_lt (valuation_bound_monomial_eval (seven_component_weight_bound m) (integral_weight_coeff_bound v e z) I) hI

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1
