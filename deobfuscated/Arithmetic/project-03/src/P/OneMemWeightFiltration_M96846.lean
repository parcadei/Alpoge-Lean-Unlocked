module
public import P.BoundedPolynomialPresentation_M34677

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

namespace BoundedPolynomialPresentation

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : BoundedPolynomialPresentation ι κ c p)
  (K : Type) [Field K]

private def bivariate_factor {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem graded_term_mul {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    bivariate_factor e i q * bivariate_factor e' i' q' = bivariate_factor (e + e') (i + i') (q * q') := by
  simp only [bivariate_factor, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem weighted_coefficient_linear {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω m = a * finrank_adjoin_le_card_of_galois_labels p ω₁ m + b * finrank_adjoin_le_card_of_galois_labels p ω₂ m := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem weight_single_relation {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : RelationTerm dep) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v 1) = ω v.1.1 * exists_monic_division_degree_bound p v := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem adjoint_weight_zero {ν : Type} {dep : ν → ℕ} (m : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (0 : ν → ℝ) m = 0 := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]

private theorem weight_filtration_mono {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem one_mem_weight_filtration {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Q := 0) (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

private def extended_weight : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def extended_weight_2 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def weighted_bivariate_support_condition (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (AnalyticCoordinateData K 2 ι))) (m : Mat_100 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : AnalyticCoordinateData K 2 ι), F = bivariate_factor e i q ∧
    (e : ℝ) = p * finrank_adjoin_le_card_of_galois_labels p (extended_weight (κ := κ)) m ∧ (i : ℝ) = p * finrank_adjoin_le_card_of_galois_labels p (extended_weight_2 (κ := κ)) m ∧
      q ∈ weight_filtration_1 p _ K τ (finrank_adjoin_le_card_of_galois_labels p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem polynomial_condition_one_zero (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    weighted_bivariate_support_condition p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [bivariate_factor], by simp [finrank_adjoin_le_card_of_galois_labels], by simp [finrank_adjoin_le_card_of_galois_labels], by
    simpa [finrank_adjoin_le_card_of_galois_labels] using one_mem_weight_filtration K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem weighted_bivariate_support_condition.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : weighted_bivariate_support_condition p K τ ω F m) (h' : weighted_bivariate_support_condition p K τ ω F' m') :
    weighted_bivariate_support_condition p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, lie_bracket_eq_zero_of_ne, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', graded_term_mul .., ?_, ?_, ?_⟩
  · simp only [finrank_adjoin_le_card_of_galois_labels, map_add] at he lie_bracket_eq_zero_of_ne ⊢
    push_cast
    rw [he, lie_bracket_eq_zero_of_ne]
    ring
  · simp only [finrank_adjoin_le_card_of_galois_labels, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [finrank_adjoin_le_card_of_galois_labels, map_add] using mul_mem_weight_filtration_add_2 hq hq'

private theorem witt_eval_weight_bound (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (aeval_witt_coordinates p K (S.ρ b)).coeff 0 ∈ weight_filtration_1 p _ K τ (c * t₀ / p))
    (v : RelationTerm fun _ : ι ⊕ Option κ => 2) :
    weighted_bivariate_support_condition p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.iterated_polynomial_witt_lift K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [iterated_polynomial_witt_lift, bivariate_factor, exists_universal_support_polynomial, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [weight_single_relation, extended_weight, hl]
    · simp [weight_single_relation, extended_weight_2, hl]
    · refine mem_iff_support_weight_le.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_relation]
      simp only [hl, Sum.elim_inl]
      exact (weight_single_relation (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [iterated_polynomial_witt_lift, bivariate_factor, WittVector.teichmuller_coeff_zero]
      · simp [weight_single_relation, extended_weight, hl]
      · simp only [weight_single_relation, extended_weight_2, exists_monic_division_degree_bound, hl, hj']
        field_simp
        simp
      · simpa [weight_single_relation, hl] using one_mem_weight_filtration K τ
    · refine Or.inl ?_
      simp only [iterated_polynomial_witt_lift]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (aeval_witt_coordinates p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [iterated_polynomial_witt_lift, WittVector.teichmuller_coeff_zero, bivariate_factor, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [weight_single_relation, extended_weight, exists_monic_division_degree_bound, hl, hj']
        field_simp
        simp
      · simp [weight_single_relation, extended_weight_2, hl]
      · refine weight_filtration_mono K (le_of_eq ?_) (hρ b)
        simp [weight_single_relation, exists_monic_division_degree_bound, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [iterated_polynomial_witt_lift]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem witt_eval_weight_filtration (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (aeval_witt_coordinates p K (S.ρ b)).coeff 0 ∈ weight_filtration_1 p _ K τ (c * t₀ / p))
    (m : Mat_100 fun _ : ι ⊕ Option κ => 2) :
    weighted_bivariate_support_condition p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.iterated_polynomial_witt_lift K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using polynomial_condition_one_zero K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using polynomial_condition_one_zero K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (witt_eval_weight_bound S K τ t₀ hρ v)

private theorem witt_monomial_weight (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (aeval_witt_coordinates p K S.Δ).coeff 0 ∈ weight_filtration_1 p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (aeval_witt_coordinates p K (S.ρ b)).coeff 0 ∈ weight_filtration_1 p _ K τ (c * t₀ / p))
    (m : Mat_100 fun _ : ι ⊕ Option κ => 2)
    (hm₁ : finrank_adjoin_le_card_of_galois_labels p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : finrank_adjoin_le_card_of_galois_labels p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((aeval_witt_coordinates p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.iterated_polynomial_witt_lift K) (monomial m 1)).coeff j)) ∈ weight_filtration_1 p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases witt_eval_weight_filtration S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, bivariate_factor, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h_le_7686
  swap
  · simp
  subst h_le_7686
  have h_le_639 : (j : ℝ) < p := Nat.cast_lt.2 hj
  have h_loc_16609 := weighted_coefficient_linear (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := extended_weight (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [extended_weight]; ring) m
  have h_loc_6359 := weighted_coefficient_linear (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := extended_weight_2 (κ := κ)) (ω₂ := extended_weight (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [extended_weight, extended_weight_2]) m
  set y := finrank_adjoin_le_card_of_galois_labels p (extended_weight (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_le_1077 : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le h_le_1077, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine weight_filtration_mono K ?_ (mul_mem_weight_filtration_add_2 hq (pow_mem_weight_filtration_4 hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub h_le_1077]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end BoundedPolynomialPresentation

open BoundedPolynomialPresentation

theorem polynomial_submodule_condition : polynomial_elimination_property_6 := by
  intro hcf hlo_119 ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.total_degree_le_2 ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.total_degree_le_1 b) ht₀ fun l => (hτ l).2).1
  have h₁ := hlo_119 ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := hlo_119 ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (mem_iff_support_weight_le.2 fun a _ => (adjoint_weight_zero a).le)
  rw [exists_uniform_growth_exponent, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)) =>
      Polynomial.eval ((aeval_witt_coordinates p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        weight_filtration_1 p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have h_monic_17 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_monic_17, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (witt_monomial_weight S K τ t₀ γ ht₀ hΔ hρ m
    (mem_iff_support_weight_le.1 h₁ m hm) (mem_iff_support_weight_le.1 h₂ m hm) (Finset.mem_range.1 hj))

end w_arith.scalar_extension_condition_1.EffectiveForm_1
