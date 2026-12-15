import P.MemWeightFiltrationMono_M23824
import P.LiftedDerivativeEq_M64798

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section h_arg_2131

omit [CharP K p] in
private theorem prime_pow_mul_div_pred_eq (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem witt_condition_of_weight_bounds {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    MultivariatePolynomial_2.witt_coefficient_condition (real_weight_polynomial_complexity_filtration p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (witt_component_operator n D) := by
  refine witt_condition_scaled_sum n fun i hi => ?_
  rw [mem_scaled_filtration_iff_1, prime_pow_mul_div_pred_eq hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem mem_weight_filtration_of_scaled_filtration {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : IntegralPolynomialModel.polynomial_coordinate_index K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (real_weight_polynomial_complexity_filtration p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ weight_filtration_1 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [mem_scaled_filtration_iff_1, prime_pow_mul_div_pred_eq (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem witt_coeff_mem_of_lt {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (witt_component_operator n D).coeff j ∈
      weight_filtration_1 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  mem_weight_filtration_of_scaled_filtration hj
    (witt_condition_of_weight_bounds (by omega) hD j (by omega))

omit [CharP K p] in
theorem neg_sum_coeff_weight_bound {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (IntegralPolynomialModel.polynomial_coordinate_index K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ weight_filtration_1 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-witt_component_operator n D).coeff j ∈
      weight_filtration_1 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  mem_weight_filtration_of_scaled_filtration hj
    ((witt_condition_of_weight_bounds (by omega) hD).exi_106 j (by omega))

end h_arg_2131

section Relations

omit [CharP K p] in
private theorem universal_coordinate_witt_condition {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    MultivariatePolynomial_2.witt_coefficient_condition (real_weight_polynomial_complexity_filtration p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (exists_universal_support_polynomial p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : RelationTerm fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j = X v := MultivariatePolynomialTheory.support_polynomial_top_coeff v
  rw [mem_scaled_filtration_iff_1, hX]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem scalar_mem_scaled_filtration_zero {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (IntegralPolynomialModel.polynomial_coordinate_index K n ι) r ∈ (real_weight_polynomial_complexity_filtration p K n τ u).F 0 := by
  rw [mem_scaled_filtration_iff_1, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact constant_mem_unit_weight_filtration r le_rfl

omit [CharP K p] in
private theorem witt_coeff_condition_eval {σ S : Type} [CommRing S] [Algebra K S] {Φ : MultivariatePolynomial_2.Mri_100 S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ e m (IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K x P) := by
  rw [IntegralPolynomialModel.witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  refine ((MultivariatePolynomial_2.witt_coefficient_condition.algebraic_relation_of_cofinite_specializations hK (P.coeff a)).mul (witt_coefficient_condition_prod_pow _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem mem_weight_filtration_of_index_bound {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : IntegralPolynomialModel.polynomial_coordinate_index K n ι}
    (h : A ∈ (real_weight_polynomial_complexity_filtration p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ weight_filtration_1 p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [mem_scaled_filtration_iff_1] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem witt_polynomial_coeff_bound (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (sum_indexed_witt_vector p K n (β := β) den).coeff j ∈
      weight_filtration_1 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  mem_weight_filtration_of_index_bound (Int.cast_natCast c)
    (witt_coeff_condition_eval (scaled_filtration_monotone τ (by positivity)) (scalar_mem_scaled_filtration_zero τ _)
      (fun a => universal_coordinate_witt_condition (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem rational_substitution_weight_bound (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num l).coeff j ∈
      weight_filtration_1 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (real_weight_polynomial_complexity_filtration p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    scaled_filtration_monotone τ (by positivity)
  have huni : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (real_weight_polynomial_complexity_filtration p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K l) := fun l =>
    universal_coordinate_witt_condition (fun l => (hτ l).2) l hj
  have hK := scalar_mem_scaled_filtration_zero (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have h_loc_15074 := witt_coeff_condition_eval hΦ hK (fun a => huni (.inl a)) hden
  have h_ne_zero_1059 := witt_coeff_condition_eval hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : MultivariatePolynomial_2.witt_coefficient_condition (real_weight_polynomial_complexity_filtration p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num l) := by
    simp only [IntegralPolynomialModel.right_witt_coordinate_lift, sub_eq_add_neg]
    exact (h_loc_15074.mul (huni (.inr l))).add (h_ne_zero_1059.exi_106.mono hΦ (by omega))
  exact mem_weight_filtration_of_index_bound (by norm_num) (hrel j le_rfl)

end Relations

end ExplicitBounds_1.PolynomialDegreeBounds_1
