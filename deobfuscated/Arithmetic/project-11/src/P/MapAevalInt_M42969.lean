import P.PresentationBound_M80614
import P.MemBinaryPadicWeightFiltrationOfLe_M50092
import P.WeightSingle_M81211
import P.TruncateEqIffCoeffEq_M14500
import P.FgAdjoinAndIsTranscendenceBasis_M92309

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section h_arg_5402

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

private theorem witt_coefficient_int_cast (c : ℤ) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | succ i ih => push_cast; exact ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | pred i ih => simpa [sub_eq_add_neg] using ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.exi_106

private theorem witt_coefficient_condition_prod {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, MultivariatePolynomial_2.witt_coefficient_condition Φ (γ i) m (c i)) : MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem witt_coefficient_condition_aeval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, MultivariatePolynomial_2.witt_coefficient_condition Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    witt_coefficient_condition_prod _ fun n _ => (hU n).pow (a n)
  have h2 := (witt_coefficient_int_cast (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact MultivariatePolynomial_2.witt_coefficient_condition.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end h_arg_5402

private theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def presentation_polynomial_map : WittCoordinateLift p (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (Pol_101 K (presentation_bound r m)) := fun y =>
  if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + aeval (exists_universal_support_polynomial p (presentation_bound r m) K) (idempotent_relation_polynomial
            r)
  else if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 then
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 + aeval (exists_universal_support_polynomial p (presentation_bound r m) K) (presentation_polynomial
            r)
  else exists_universal_support_polynomial p (presentation_bound r m) K y

private def presentation_witt_lift : WittCoordinateLift p (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (Pol_101 K (presentation_bound r m)) := fun y =>
  if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - aeval (exists_universal_support_polynomial p (presentation_bound r m) K) (idempotent_relation_polynomial
            r)
  else if y = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 then
    exists_universal_support_polynomial p (presentation_bound r m) K w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 - aeval (exists_universal_support_polynomial p (presentation_bound r m) K) (presentation_polynomial
            r)
  else exists_universal_support_polynomial p (presentation_bound r m) K y

private theorem vector_covector_operator_eq_eval :
    vector_covector_operator p K r m = ev (p := p) K (presentation_bound r m) (presentation_polynomial_map p K r m) := rfl

private theorem coordinate_map_eq_eval :
    presentation_hom p K r m = ev (p := p) K (presentation_bound r m) (presentation_witt_lift p K r m) := rfl

end Points

private theorem rel_scaled_eq_zero (r : ℕ) : w_arith.translated_modular_norm.rel r 0 = X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - idempotent_relation_polynomial r := rfl

private theorem eval_relations_eq_zero_iff (r : ℕ) : w_arith.translated_modular_norm.rel r 1 = X w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 - presentation_polynomial r := rfl

private theorem aeval_eq_of_agree_on_variables {r : ℕ} {A : Type} [CommRing A] {f f' : w_arith.translated_modular_norm.IntegralLieBracketBasis r → A}
    (h : ∀ y, y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients → y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 → f y = f' y) :
    aeval f (idempotent_relation_polynomial r) = aeval f' (idempotent_relation_polynomial r) ∧
      aeval f (presentation_polynomial r) = aeval f' (presentation_polynomial r) := by
  have hu : ∀ v j, f (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) = f' (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (w_arith.translated_modular_norm.IntegralLieBracketBasis.q i) = f' (w_arith.translated_modular_norm.IntegralLieBracketBasis.q i) :=
      fun i => h _ (by simp) (by simp)
  have dependent_of_height_axioms : f w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling = f' w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling := h _ (by simp) (by simp)
  have hbe : f w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 = f' w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100 := h _ (by simp) (by simp)
  constructor <;> simp [idempotent_relation_polynomial, presentation_polynomial, w_arith.translated_modular_norm.exists_uniform_valuation_bound_of_is_algebraic, map_prod, hu, hq, dependent_of_height_axioms, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem nonzero_presentation_support {y : w_arith.translated_modular_norm.IntegralLieBracketBasis r} (ha : y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (hb : y ≠
    w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122) :
    presentation_polynomial_map p K r m y = exists_universal_support_polynomial p (presentation_bound r m) K y ∧
      presentation_witt_lift p K r m y = exists_universal_support_polynomial p (presentation_bound r m) K y := by
  simp [presentation_polynomial_map, presentation_witt_lift, ha, hb]

private theorem circuit_coefficients_eq_first_coordinate :
    presentation_witt_lift p K r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = triple_witt_coordinates p K r m 0 := by
  simp [presentation_witt_lift, triple_witt_coordinates, rel_scaled_eq_zero, map_sub]

private theorem injective_family_eq_second_coordinate :
    presentation_witt_lift p K r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 = triple_witt_coordinates p K r m 1 := by
  simp [presentation_witt_lift, triple_witt_coordinates, eval_relations_eq_zero_iff, map_sub]

end Points

theorem eval_vector_covector_operator (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) :
    presentation_hom p (padic_matrix_set_transform p) r m (vector_covector_operator p (padic_matrix_set_transform p) r m Q) = Q := by
  set K := padic_matrix_set_transform p
  set φ : Pol_101 K (presentation_bound r m) →+* Pol_101 K (presentation_bound r m) := (presentation_hom p K r m).toRingHom
  set U := exists_universal_support_polynomial p (presentation_bound r m) K
  set z := presentation_witt_lift p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := truncate_eval_universal_witt (K := K) z
  have hR : ∀ R : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_le_1608
    rw [map_aeval_int, map_aeval_int (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← map_aeval_int (WittVector.truncate (m + 1)) z R, h_le_1608]
  have hc := aeval_eq_of_agree_on_variables (f := z) (f' := U) fun y ha hb =>
    (nonzero_presentation_support ha hb).2
  have h : ∀ l, WittVector.truncate (presentation_bound r m l) (WittCoordinateLift.map φ (presentation_polynomial_map p K r m) l) =
      WittVector.truncate (presentation_bound r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (presentation_polynomial_map p K r m l)) = _
    by_cases ha : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
    · subst ha
      rw [show presentation_polynomial_map p K r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = U w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + aeval U
          (idempotent_relation_polynomial r) by simp [presentation_polynomial_map, U],
        map_add, map_add, hR _ hc.1, hT,
        show z w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = U w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - aeval U (idempotent_relation_polynomial r)
            by simp [z, presentation_witt_lift, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122
    · subst hb
      rw [show presentation_polynomial_map p K r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 = U w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 + aeval U
          (presentation_polynomial r) by
          simp [presentation_polynomial_map, U],
        map_add, map_add, hR _ hc.2, hT,
        show z w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 = U w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 - aeval U (presentation_polynomial r)
            by simp [z, presentation_witt_lift, U],
        map_sub, sub_add_cancel]
    rw [(nonzero_presentation_support ha hb).1, hT]
    exact congrArg _ (nonzero_presentation_support ha hb).2
  calc presentation_hom p K r m (vector_covector_operator p K r m Q)
      = ev K (presentation_bound r m) (WittCoordinateLift.map φ (presentation_polynomial_map p K r m)) Q := by
        rw [vector_covector_operator_eq_eval]; exact map_coordinate_eval _ _ _
    _ = ev K (presentation_bound r m) U Q := by rw [ev_eq_of_truncate_eq h]
    _ = Q := eval_elimination_coordinate Q

theorem coordinate_map_first (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    presentation_hom p (padic_matrix_set_transform p) r m (X ⟨(w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, j), hj⟩) = (triple_witt_coordinates p _ r m 0).coeff
        j := by
  refine (ev_variable (p := p) (K := padic_matrix_set_transform p) (dep := presentation_bound r m) _ ⟨(w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, j),
      hj⟩).trans ?_
  change (presentation_witt_lift p (padic_matrix_set_transform p) r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).coeff j = _
  rw [circuit_coefficients_eq_first_coordinate]

theorem coordinate_map_second (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    presentation_hom p (padic_matrix_set_transform p) r m (X ⟨(w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, j), hj⟩) = (triple_witt_coordinates p _ r m 1).coeff
        j := by
  refine (ev_variable (p := p) (K := padic_matrix_set_transform p) (dep := presentation_bound r m) _ ⟨(w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122, j),
      hj⟩).trans ?_
  change (presentation_witt_lift p (padic_matrix_set_transform p) r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).coeff j = _
  rw [injective_family_eq_second_coordinate]

theorem coordinate_map_variable (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (hb : y ≠ w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122) :
    presentation_hom p (padic_matrix_set_transform p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (ev_variable (p := p) (K := padic_matrix_set_transform p) (dep := presentation_bound r m) _ ⟨(y, j), hj⟩).trans ?_
  change (presentation_witt_lift p (padic_matrix_set_transform p) r m y).coeff j = _
  rw [(nonzero_presentation_support ha hb).2]
  exact MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (p := p) (K := padic_matrix_set_transform p) (dep := presentation_bound r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem presentation_witt_coeff_condition {T : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)} {g : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℕ}
    {z : WittCoordinateLift p (w_arith.translated_modular_norm.IntegralLieBracketBasis r) (Pol_101 K (presentation_bound r m))}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) T) (g l) m (z l))
    {A : Pol_101 K (presentation_bound r m)} {γ : ℝ}
    (hA : A ∈ weight_filtration_1 p (presentation_bound r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (presentation_bound r m) z A ∈ weight_filtration_1 p (presentation_bound r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := witt_eval_mem_filtration (Q := A) (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) T)
    MultivariatePolynomials_1.polynomial_filtration_monotone_2 MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := mem_iff_support_weight_le.1 hA a ha
      rw [adjoint_weight_one_eq_sum] at h2
      have e : ∑ l, (g l : ℝ) * ((exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ (presentation_bound r m l)) =
          (∑ l, (g l : ℝ) * (exists_ring_maps_with_nilpotent_images p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (MultivariatePolynomials_1.mem_weight_filtration_2 (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem witt_coefficient_condition_of_variables (T : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) (l : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (exists_universal_support_polynomial p (presentation_bound r m) K l) :=
  (witt_coeff_universal_support (p := p) (K := K) T l m).ideal_morphism_transport (by split_ifs <;> simp)

private theorem universal_support_polynomial_bound_2 (l : w_arith.translated_modular_norm.IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (presentation_bound r m) K l) := by
  simpa using witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) Finset.univ l

private theorem universal_support_aeval_bound (f : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) Finset.univ) c m
      (aeval (exists_universal_support_polynomial p (presentation_bound r m) K) f) :=
  (witt_coefficient_condition_aeval MultivariatePolynomials_1.polynomial_filtration_monotone_2 zero_le_one universal_support_polynomial_bound_2 f).mono
    MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by rw [mul_one]; exact_mod_cast hf)

private theorem total_degree_pair_bounds (hr : 2 ≤ r) :
    (idempotent_relation_polynomial r).totalDegree ≤ 6 * r ^ 4 ∧ (presentation_polynomial r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : w_arith.translated_modular_norm.IntegralLieBracketBasis r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show idempotent_relation_polynomial r = X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - w_arith.translated_modular_norm.rel r 0 by rw [rel_scaled_eq_zero]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (relation_polynomial_bound hr 0).1)
  · rw [show presentation_polynomial r = X w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 - w_arith.translated_modular_norm.rel r 1 by rw [eval_relations_eq_zero_iff]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (relation_polynomial_bound hr 1).1)

end Degrees

theorem operator_mem_weight_filtration (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) (hQ : Q ∈ weight_filtration_1 p (presentation_bound r m) _ 1 x) :
    presentation_hom p (padic_matrix_set_transform p) r m Q ∈ weight_filtration_1 p (presentation_bound r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) (padic_matrix_set_transform p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (presentation_witt_lift p (padic_matrix_set_transform p) r m l) := by
    intro l
    by_cases ha : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
    · subst ha; rw [circuit_coefficients_eq_first_coordinate]; exact universal_support_aeval_bound _ (relation_polynomial_bound hr 0).1
    by_cases hb : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122
    · subst hb; rw [injective_family_eq_second_coordinate]; exact universal_support_aeval_bound _ (relation_polynomial_bound hr 1).1
    rw [(nonzero_presentation_support ha hb).2]
    exact universal_support_polynomial_bound_2 l |>.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 h1
  have := MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz hQ
  rw [coordinate_map_eq_eval]
  convert this using 2
  push_cast; ring

theorem integral_presentation_condition_1 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) (hy : 0 ≤ y) (hx : Q ∈ weight_filtration_1 p (presentation_bound r m) _ 1 x)
    (hQ : Q ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) y) :
    vector_covector_operator p (padic_matrix_set_transform p) r m Q ∈ weight_filtration_1 p (presentation_bound r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      vector_covector_operator p (padic_matrix_set_transform p) r m Q ∈ weight_filtration_1 p (presentation_bound r m) _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients,
          w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) y := by
  set K := padic_matrix_set_transform p
  set T : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r) := {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}
  set U := exists_universal_support_polynomial p (presentation_bound r m) K
  set z := presentation_polynomial_map p K r m
  obtain ⟨hA, hB⟩ := total_degree_pair_bounds hr
  rw [vector_covector_operator_eq_eval]
  constructor
  ·
    set g : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := universal_support_polynomial_bound_2 (p := p) (K := K) (m := m) l
      by_cases ha : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
      · subst ha
        simp only [g, z, presentation_polynomial_map, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by simp)).add
          ((universal_support_aeval_bound _ hA).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by simp))
      by_cases hb : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122
      · subst hb
        simp only [g, z, presentation_polynomial_map, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by simp)).add
          ((universal_support_aeval_bound _ hB).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by simp))
      simpa [g, z, T, ha, hb, (nonzero_presentation_support ha hb).1] using hU
    have hg : Q ∈ weight_filtration_1 p (presentation_bound r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_iff_support_weight_le.2 fun a ha => ?_
      have e : finrank_adjoin_le_card_of_galois_labels p (fun l => (g l : ℝ)) a = finrank_adjoin_le_card_of_galois_labels p 1 a + 6 * (r : ℝ) ^ 4 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a := by
        rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hl]; ring
        · simp [g, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hl]
      rw [e]
      have := mem_iff_support_weight_le.1 hx a ha
      have := mem_iff_support_weight_le.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [MultivariatePolynomials_1.univ_coefficient_eq_one] using presentation_witt_coeff_condition hz hg
  ·
    set U' : w_arith.translated_modular_norm.IntegralLieBracketBasis r → WittVector p (Pol_101 K (presentation_bound r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
      · simpa [U', hs] using witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) T s
    have hc := aeval_eq_of_agree_on_variables (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (w_arith.translated_modular_norm.IntegralLieBracketBasis r) ℤ, aeval U R = aeval U' R →
        MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (witt_coefficient_condition_aeval MultivariatePolynomials_1.polynomial_filtration_monotone_2 le_rfl hU' R).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by simp)
    set w : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (presentation_bound r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
      · subst ha
        simpa [w, z, presentation_polynomial_map, T] using
          (witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) T w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).add (h0 _ hc.1)
      by_cases hb : l = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122
      · subst hb
        simpa [w, z, presentation_polynomial_map, T, ha] using
          (witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) T w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122).add (h0 _ hc.2)
      simpa [w, z, (nonzero_presentation_support ha hb).1] using witt_coefficient_condition_of_variables (p := p) (K := K) (m := m) T l
    refine presentation_witt_coeff_condition (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
    split_ifs <;> simp

end ExplicitBounds_1.PolynomialDegree_4
