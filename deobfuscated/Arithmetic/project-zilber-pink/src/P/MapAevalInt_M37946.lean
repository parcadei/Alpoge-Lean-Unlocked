import P.PrimeSubmoduleBound_M80970
import P.WeightSingle_M81211
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

namespace PolynomialNormalForm

section witt_coefficient_condition
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

theorem witt_coefficient_int_cast (c : ℤ) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | succ i ih => push_cast; exact ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.exi_106

theorem witt_coefficient_condition_prod {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, MultivariatePolynomial_2.witt_coefficient_condition Φ (γ i) m (c i)) : MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | insert i t enlarged_index_coordinate_polynomial ih =>
    rw [Finset.prod_insert enlarged_index_coordinate_polynomial, Finset.sum_insert enlarged_index_coordinate_polynomial]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem witt_coefficient_condition_aeval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, MultivariatePolynomial_2.witt_coefficient_condition Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    witt_coefficient_condition_prod _ fun n _ => (hU n).pow (a n)
  have h2 := (witt_coefficient_int_cast (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine MultivariatePolynomial_2.witt_coefficient_condition.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end witt_coefficient_condition

section TorusCoordinateRealization
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def block_witt_lift : WittCoordinateLift p (IntegralLieBracketBasis r) (Pol_101 K (block_index r m)) := fun y => if y = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r)
    else if y = IntegralLieBracketBasis.exi_122 then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122 + aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r) else exists_universal_support_polynomial p (block_index r m) K y
def blo_106 : WittCoordinateLift p (IntegralLieBracketBasis r) (Pol_101 K (block_index r m)) := fun y => if y = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r)
    else if y = IntegralLieBracketBasis.exi_122 then exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122 - aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r) else exists_universal_support_polynomial p (block_index r m) K y

theorem directional_difference_product_bound : vector_covector_operator p K r m = ev (p := p) K (block_index r m) (block_witt_lift p K r m) := rfl
theorem coordinate_substitution_eq_eval : triangular_coordinate_shear p K r m = ev (p := p) K (block_index r m) (blo_106 p K r m) := rfl
end TorusCoordinateRealization

theorem derivation_comparison_of_transcendence_basis (r : ℕ) : rel r 0 = X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - idempotent_equation r := rfl
theorem second_relation_eq_sub (r : ℕ) : rel r 1 = X IntegralLieBracketBasis.exi_122 - idempotent_polynomial r := rfl

theorem aeval_auxiliary_polynomials_congr {r : ℕ} {A : Type} [CommRing A] {f f' : IntegralLieBracketBasis r → A}
    (h : ∀ y, y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients → y ≠ IntegralLieBracketBasis.exi_122 → f y = f' y) : aeval f (idempotent_equation r) = aeval f' (idempotent_equation r) ∧ aeval f (idempotent_polynomial r) = aeval f' (idempotent_polynomial r) := by
  have hu : ∀ v j, f (IntegralLieBracketBasis.u v j) = f' (IntegralLieBracketBasis.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (IntegralLieBracketBasis.q i) = f' (IntegralLieBracketBasis.q i) := fun i => h _ (by simp) (by simp)
  have dependent_of_height_axioms : f IntegralLieBracketBasis.exists_bounded_projective_scaling = f' IntegralLieBracketBasis.exists_bounded_projective_scaling := h _ (by simp) (by simp)
  have hbe : f IntegralLieBracketBasis.loc_100 = f' IntegralLieBracketBasis.loc_100 := h _ (by simp) (by simp)
  constructor <;> simp [idempotent_equation, idempotent_polynomial, exists_uniform_valuation_bound_of_is_algebraic, map_prod, hu, hq, dependent_of_height_axioms, hbe]

end PolynomialNormalForm


namespace PolynomialNormalForm
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def integral_idempotent_presentations (r : ℕ) : Finset (IntegralLieBracketBasis r) := {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}
def idempotent_presentation_size_1 (r : ℕ) (l : IntegralLieBracketBasis r) : ℕ := if l ∈ integral_idempotent_presentations r then 1 + 6 * r ^ 4 else 1
def idempotent_presentation_size (r : ℕ) (l : IntegralLieBracketBasis r) : ℕ := if l ∈ integral_idempotent_presentations r then 1 else 0

theorem idempotent_presentations_ne : (IntegralLieBracketBasis.exi_122 : IntegralLieBracketBasis r) ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients := by simp

theorem block_witt_lift_eq_support_polynomial {y : IntegralLieBracketBasis r} (ha : y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (hb : y ≠ IntegralLieBracketBasis.exi_122) : blo_106 p K r m y = exists_universal_support_polynomial p (block_index r m) K y := by
  simp [blo_106, ha, hb]
theorem block_witt_lift_eq_universal {y : IntegralLieBracketBasis r} (ha : y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (hb : y ≠ IntegralLieBracketBasis.exi_122) : block_witt_lift p K r m y = exists_universal_support_polynomial p (block_index r m) K y := by
  simp [block_witt_lift, ha, hb]
theorem aeval_first_relation : blo_106 p K r m IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = aeval (exists_universal_support_polynomial p (block_index r m) K) (rel r 0) := by
  simp [blo_106, derivation_comparison_of_transcendence_basis, map_sub]
theorem aeval_second_relation : blo_106 p K r m IntegralLieBracketBasis.exi_122 = aeval (exists_universal_support_polynomial p (block_index r m) K) (rel r 1) := by
  simp [blo_106, second_relation_eq_sub, map_sub, idempotent_presentations_ne]
theorem block_witt_lift_circuit : block_witt_lift p K r m IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exists_polynomial_circuit_coefficients + aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_equation r) := by
  simp [block_witt_lift]
theorem block_witt_lift_injective_family : block_witt_lift p K r m IntegralLieBracketBasis.exi_122 = exists_universal_support_polynomial p (block_index r m) K IntegralLieBracketBasis.exi_122 + aeval (exists_universal_support_polynomial p (block_index r m) K) (idempotent_polynomial r) := by
  simp [block_witt_lift, idempotent_presentations_ne]

theorem substitution_vector_covector_operator (Q : Pol_101 K (block_index r m)) : triangular_coordinate_shear p K r m (vector_covector_operator p K r m Q) = Q := by
  set φ : Pol_101 K (block_index r m) →+* Pol_101 K (block_index r m) := (triangular_coordinate_shear p K r m : Pol_101 K (block_index r m) →+* Pol_101 K (block_index r m)) with hφ
  set U := exists_universal_support_polynomial p (block_index r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (blo_106 p K r m l) := fun l => truncate_eval_universal_witt (K := K) (dep := block_index r m) (blo_106 p K r m) l
  have hR : ∀ R : MvPolynomial (IntegralLieBracketBasis r) ℤ, aeval (blo_106 p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_le_1608
    rw [map_aeval_int (WittVector.map φ) U R, map_aeval_int (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← map_aeval_int (WittVector.truncate (m + 1)) (blo_106 p K r m) R, h_le_1608]
  have h_loc_13567 := (aeval_auxiliary_polynomials_congr (f := blo_106 p K r m) (f' := U) fun y ha hb => block_witt_lift_eq_support_polynomial ha hb)
  have h : ∀ l, WittVector.truncate (block_index r m l) (WittCoordinateLift.map φ (block_witt_lift p K r m) l) =
      WittVector.truncate (block_index r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (block_witt_lift p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
    · subst ha
      rw [block_witt_lift_circuit, map_add, map_add, hR _ h_loc_13567.1, hT]
      rw [show blo_106 p K r m IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = U IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - aeval U (idempotent_equation r) by simp [blo_106, U], map_sub, sub_add_cancel]
    by_cases hb : l = IntegralLieBracketBasis.exi_122
    · subst hb
      rw [block_witt_lift_injective_family, map_add, map_add, hR _ h_loc_13567.2, hT]
      rw [show blo_106 p K r m IntegralLieBracketBasis.exi_122 = U IntegralLieBracketBasis.exi_122 - aeval U (idempotent_polynomial r) by simp [blo_106, U, idempotent_presentations_ne], map_sub, sub_add_cancel]
    rw [block_witt_lift_eq_universal ha hb, hT, block_witt_lift_eq_support_polynomial ha hb]
  calc triangular_coordinate_shear p K r m (vector_covector_operator p K r m Q) = ev K (block_index r m) (WittCoordinateLift.map φ (block_witt_lift p K r m)) Q := by
        rw [directional_difference_product_bound]; exact map_coordinate_eval _ _ _
    _ = ev K (block_index r m) U Q := by rw [ev_eq_of_truncate_eq h]
    _ = Q := eval_elimination_coordinate Q

theorem substitution_first_coordinate (j : ℕ) (hj : j < m + 1) :
    triangular_coordinate_shear p K r m (X ⟨(IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, j), hj⟩) = (witt_lift_of_constraints p K r m 0).coeff j := by
  rw [coordinate_substitution_eq_eval]
  refine (ev_variable (p := p) (K := K) (dep := block_index r m) (blo_106 p K r m) ⟨(IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, j), hj⟩).trans ?_
  show (blo_106 p K r m IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).coeff j = _
  rw [aeval_first_relation]; rfl

theorem substitution_second_coordinate (j : ℕ) (hj : j < m + 1) :
    triangular_coordinate_shear p K r m (X ⟨(IntegralLieBracketBasis.exi_122, j), hj⟩) = (witt_lift_of_constraints p K r m 1).coeff j := by
  rw [coordinate_substitution_eq_eval]
  refine (ev_variable (p := p) (K := K) (dep := block_index r m) (blo_106 p K r m) ⟨(IntegralLieBracketBasis.exi_122, j), hj⟩).trans ?_
  show (blo_106 p K r m IntegralLieBracketBasis.exi_122).coeff j = _
  rw [aeval_second_relation]; rfl

theorem substitution_other_coordinate (y : IntegralLieBracketBasis r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) (hb : y ≠ IntegralLieBracketBasis.exi_122) :
    triangular_coordinate_shear p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [coordinate_substitution_eq_eval]
  refine (ev_variable (p := p) (K := K) (dep := block_index r m) (blo_106 p K r m) ⟨(y, j), hj⟩).trans ?_
  show (blo_106 p K r m y).coeff j = _
  rw [block_witt_lift_eq_support_polynomial ha hb]
  exact Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (p := p) (K := K) (dep := block_index r m) (l := y) hj

end Main
end PolynomialNormalForm

namespace PolynomialNormalForm
section PolynomialGrowthFiltration
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem finite_presentation_weight_bound {T : Finset (IntegralLieBracketBasis r)} {g : IntegralLieBracketBasis r → ℕ} {z : WittCoordinateLift p (IntegralLieBracketBasis r) (Pol_101 K (block_index r m))}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) T) (g l) m (z l))
    {A : Pol_101 K (block_index r m)} {γ : ℝ} (hA : A ∈ weight_filtration_1 p (block_index r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (block_index r m) z A ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := witt_eval_mem_filtration (Q := A) (witt_coefficient_filtration p (block_index r m) K (m + 1) T) MultivariatePolynomials_1.polynomial_filtration_monotone_2 MultivariatePolynomials_1.algebra_map_mem_witt_filtration_zero (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_iff_support_weight_le.1 hA a ha
      rw [adjoint_weight_one_eq_sum] at h2
      have e : ∑ l, (g l : ℝ) * ((exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ (block_index r m l)) =
          (∑ l, (g l : ℝ) * (exists_ring_maps_with_nilpotent_images p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [block_index]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := MultivariatePolynomials_1.mem_weight_filtration_2 (fun _ => le_rfl) h1
  refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem witt_coefficient_condition_of_variables (T : Finset (IntegralLieBracketBasis r)) (l : IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (exists_universal_support_polynomial p (block_index r m) K l) :=
  (witt_coeff_universal_support (p := p) (dep := block_index r m) (K := K) (n := m + 1) T l m).ideal_morphism_transport (by split_ifs <;> simp)

theorem universal_support_polynomial_bound_2 (l : IntegralLieBracketBasis r) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) Finset.univ) 1 m (exists_universal_support_polynomial p (block_index r m) K l) :=
  (witt_coefficient_condition_of_variables (p := p) (K := K) Finset.univ l).ideal_morphism_transport (by simp)

theorem total_degree_substitution_pair (hr : 2 ≤ r) : (idempotent_equation r).totalDegree ≤ 6 * r ^ 4 ∧ (idempotent_polynomial r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have complex_linear_part_basis : idempotent_equation r = X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - rel r 0 := by rw [derivation_comparison_of_transcendence_basis]; ring
  have antilinear_part_eq : idempotent_polynomial r = X IntegralLieBracketBasis.exi_122 - rel r 1 := by rw [second_relation_eq_sub]; ring
  constructor
  · rw [complex_linear_part_basis]; refine (totalDegree_sub _ _).trans (max_le ?_ (normalized_inverse_rel hr 0).1); rw [totalDegree_X]; exact h1
  · rw [antilinear_part_eq]; refine (totalDegree_sub _ _).trans (max_le ?_ (normalized_inverse_rel hr 1).1); rw [totalDegree_X]; exact h1

theorem witt_lift_eval_formula (f : MvPolynomial (IntegralLieBracketBasis r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (exists_universal_support_polynomial p (block_index r m) K) f) :=
  (witt_coefficient_condition_aeval MultivariatePolynomials_1.polynomial_filtration_monotone_2 zero_le_one universal_support_polynomial_bound_2 f).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2
    (by rw [mul_one]; exact_mod_cast hf)

theorem substitution_mem_weight_filtration (hr : 2 ≤ r) (x : ℝ) (Q : Pol_101 K (block_index r m)) (hQ : Q ∈ weight_filtration_1 p (block_index r m) K 1 x) :
    triangular_coordinate_shear p K r m Q ∈ weight_filtration_1 p (block_index r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (blo_106 p K r m l) := by
    intro l
    by_cases ha : l = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
    · subst ha; rw [aeval_first_relation]; exact witt_lift_eval_formula _ (normalized_inverse_rel hr 0).1
    by_cases hb : l = IntegralLieBracketBasis.exi_122
    · subst hb; rw [aeval_second_relation]; exact witt_lift_eval_formula _ (normalized_inverse_rel hr 1).1
    rw [block_witt_lift_eq_support_polynomial ha hb]
    exact (universal_support_polynomial_bound_2 l).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 h1
  have := MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz hQ
  rw [coordinate_substitution_eq_eval]
  convert this using 2
  push_cast; ring

theorem vector_covector_operator_mem (hr : 2 ≤ r) (x y : ℝ) (Q : Pol_101 K (block_index r m)) (hy : 0 ≤ y) (hx : Q ∈ weight_filtration_1 p (block_index r m) K 1 x)
    (hab : Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) y) :
    vector_covector_operator p K r m Q ∈ weight_filtration_1 p (block_index r m) K 1 (x + 6 * r ^ 4 * y) ∧
      vector_covector_operator p K r m Q ∈ weight_filtration_1 p (block_index r m) K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) y := by
  set U := exists_universal_support_polynomial p (block_index r m) K
  obtain ⟨h_loc_13567, hRb⟩ := total_degree_substitution_pair hr
  have abv_100 : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) Finset.univ) (idempotent_presentation_size_1 r l) m (block_witt_lift p K r m l) := by
      intro l
      by_cases ha : l = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
      · subst ha
        have hg : ((idempotent_presentation_size_1 r IntegralLieBracketBasis.exists_polynomial_circuit_coefficients : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [idempotent_presentation_size_1, integral_idempotent_presentations]
        rw [hg, block_witt_lift_circuit]
        refine ((universal_support_polynomial_bound_2 _).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by linarith)).add
          ((witt_lift_eval_formula (idempotent_equation r) h_loc_13567).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by push_cast; linarith))
      by_cases hb : l = IntegralLieBracketBasis.exi_122
      · subst hb
        have hg : ((idempotent_presentation_size_1 r IntegralLieBracketBasis.exi_122 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [idempotent_presentation_size_1, integral_idempotent_presentations]
        rw [hg, block_witt_lift_injective_family]
        refine ((universal_support_polynomial_bound_2 _).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by linarith)).add
          ((witt_lift_eval_formula (idempotent_polynomial r) hRb).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by push_cast; linarith))
      have hg : ((idempotent_presentation_size_1 r l : ℕ) : ℤ) = 1 := by simp [idempotent_presentation_size_1, integral_idempotent_presentations, ha, hb]
      rw [hg, block_witt_lift_eq_universal ha hb]
      exact universal_support_polynomial_bound_2 l
    have hA : Q ∈ weight_filtration_1 p (block_index r m) K (fun l => ((idempotent_presentation_size_1 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_iff_support_weight_le.2 fun a ha => ?_
      have h1 := mem_iff_support_weight_le.1 hx a ha
      have h2 := mem_iff_support_weight_le.1 hab a ha
      have e : finrank_adjoin_le_card_of_galois_labels p (fun l => ((idempotent_presentation_size_1 r l : ℕ) : ℝ)) a = finrank_adjoin_le_card_of_galois_labels p 1 a + 6 * (r : ℝ) ^ 4 * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) a := by
        rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) <;> simp [idempotent_presentation_size_1, integral_idempotent_presentations, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := finite_presentation_weight_bound hz hA
    rw [MultivariatePolynomials_1.univ_coefficient_eq_one] at this
    rw [directional_difference_product_bound]; exact this
  · set U' : IntegralLieBracketBasis r → WittVector p (Pol_101 K (block_index r m)) := fun s => if s ∈ integral_idempotent_presentations r then 0 else U s
    have hU' : ∀ s, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) (integral_idempotent_presentations r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ integral_idempotent_presentations r
      · simp only [U', if_pos hs]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
      · simp only [U', if_neg hs]; exact (witt_coefficient_condition_of_variables (integral_idempotent_presentations r) s).ideal_morphism_transport (by simp [hs])
    have hcong : ∀ y, y ≠ IntegralLieBracketBasis.exists_polynomial_circuit_coefficients → y ≠ IntegralLieBracketBasis.exi_122 → U y = U' y := fun y ha hb => by simp [U', integral_idempotent_presentations, ha, hb]
    have h0 : ∀ R : MvPolynomial (IntegralLieBracketBasis r) ℤ, aeval U R = aeval U' R →
        MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) (integral_idempotent_presentations r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (witt_coefficient_condition_aeval MultivariatePolynomials_1.polynomial_filtration_monotone_2 le_rfl hU' R).mono MultivariatePolynomials_1.polynomial_filtration_monotone_2 (by simp)
    have hc := aeval_auxiliary_polynomials_congr hcong
    have hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (block_index r m) K (m + 1) (integral_idempotent_presentations r)) (idempotent_presentation_size r l) m (block_witt_lift p K r m l) := by
      intro l
      by_cases ha : l = IntegralLieBracketBasis.exists_polynomial_circuit_coefficients
      · subst ha
        have hg : ((idempotent_presentation_size r IntegralLieBracketBasis.exists_polynomial_circuit_coefficients : ℕ) : ℤ) = 1 := by simp [idempotent_presentation_size, integral_idempotent_presentations]
        rw [hg, block_witt_lift_circuit]
        exact ((witt_coefficient_condition_of_variables (integral_idempotent_presentations r) _).ideal_morphism_transport (by simp [integral_idempotent_presentations])).add (h0 _ hc.1)
      by_cases hb : l = IntegralLieBracketBasis.exi_122
      · subst hb
        have hg : ((idempotent_presentation_size r IntegralLieBracketBasis.exi_122 : ℕ) : ℤ) = 1 := by simp [idempotent_presentation_size, integral_idempotent_presentations]
        rw [hg, block_witt_lift_injective_family]
        exact ((witt_coefficient_condition_of_variables (integral_idempotent_presentations r) _).ideal_morphism_transport (by simp [integral_idempotent_presentations])).add (h0 _ hc.2)
      rw [block_witt_lift_eq_universal ha hb]
      exact (witt_coefficient_condition_of_variables (integral_idempotent_presentations r) l).ideal_morphism_transport (by simp [idempotent_presentation_size])
    have hw : (fun l => ((idempotent_presentation_size r l : ℕ) : ℝ)) = coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (integral_idempotent_presentations r) := by
      funext l; simp only [idempotent_presentation_size, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]; split_ifs <;> simp
    have := finite_presentation_weight_bound hz (hw ▸ hab)
    rw [directional_difference_product_bound]; exact this

end PolynomialGrowthFiltration
end PolynomialNormalForm

theorem prime_substitution_condition : witt_polynomial_condition_7 := by
  intro p _ r m hr
  refine ⟨fun Q => PolynomialNormalForm.substitution_vector_covector_operator Q, fun j hj => ⟨PolynomialNormalForm.substitution_first_coordinate j hj, PolynomialNormalForm.substitution_second_coordinate j hj⟩,
    fun y j hj ha hb => PolynomialNormalForm.substitution_other_coordinate y j hj ha hb, fun x Q _ hQ => PolynomialNormalForm.substitution_mem_weight_filtration hr x Q hQ,
    fun x y Q hy hx hab => PolynomialNormalForm.vector_covector_operator_mem hr x y Q hy hx hab⟩

end w_arith.A
