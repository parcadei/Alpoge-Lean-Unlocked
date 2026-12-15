import P.WittPolynomialEvalMap_M49657
import P.ConstantMemWeightZero_M88554

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section products_of_length_le

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem weighted_submodule_mul_le {ι κ : Type} (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) (w w' :
    ℝ) :
    witt_weight_submodule_3 p K n w r * witt_weight_submodule_3 p K n w' r ≤ witt_weight_submodule_3 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mul_mem_filtration_add hX hY, (ev K _ r).map_mul X Y⟩

private theorem polynomial_index_mem_weight_zero {ι κ : Type} (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) :
    (1 : IntegralPolynomialModel.polynomial_coordinate_index K n ι) ∈ witt_weight_submodule_3 p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, weighted_rank_zero]

private theorem filtered_submodule_product_bound {ι κ : Type} (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : IntegralPolynomialModel.polynomial_coordinate_index K n ι} (hx : x ∈ witt_weight_submodule_3 p K n w r * weight_filtration_1 p _ K 1
        (a * w))
    (hy : y ∈ witt_weight_submodule_3 p K n w' r * weight_filtration_1 p _ K 1 (a * w')) :
    x * y ∈ witt_weight_submodule_3 p K n (w + w') r * weight_filtration_1 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (weighted_submodule_mul_le r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weight_filtration_add_2 hx hy) h

private theorem weighted_submodule_mul_filtration_le {ι κ σ : Type} (r : WittCoordinateLift p κ
    (IntegralPolynomialModel.polynomial_coordinate_index K n ι))
    (z : WittCoordinateLift p σ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) (a : ℝ)
    (hz : ∀ v : RelationTerm fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ witt_weight_submodule_3 p K n (exists_monic_division_degree_bound p v) r * weight_filtration_1 p _ K 1 (a * exists_monic_division_degree_bound p v))
    (I : Mat_100 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ witt_weight_submodule_3 p K n (finrank_adjoin_le_card_of_galois_labels p 1 I) r * weight_filtration_1 p _ K 1 (a * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  have h1 : (1 : IntegralPolynomialModel.polynomial_coordinate_index K n ι) ∈ witt_weight_submodule_3 p K n 0 r * weight_filtration_1 p _ K 1 (a * 0) := by
    rw [← mul_one (1 : IntegralPolynomialModel.polynomial_coordinate_index K n ι), mul_zero]
    exact Submodule.mul_mem_mul (polynomial_index_mem_weight_zero r) (one_mem_weight_filtration_zero_1 le_rfl)
  have ten_101 (v : RelationTerm fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      witt_weight_submodule_3 p K n (k * exists_monic_division_degree_bound p v) r * weight_filtration_1 p _ K 1 (a * (k * exists_monic_division_degree_bound p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact filtered_submodule_product_bound r a ih (hz v)
  have key (s : Finset (RelationTerm fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      witt_weight_submodule_3 p K n (∑ v ∈ s, (I v : ℝ) * exists_monic_division_degree_bound p v) r *
        weight_filtration_1 p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * exists_monic_division_degree_bound p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact filtered_submodule_product_bound r a (ten_101 v (I v)) ih
  have e : finrank_adjoin_le_card_of_galois_labels p 1 I = ∑ v ∈ I.support, (I v : ℝ) * exists_monic_division_degree_bound p v := by
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem multi_index_weight_le_pow {ι κ : Type} {a : ℝ} {Q : IntegralPolynomialModel.polynomial_coordinate_index K n ι}
    (hn : 0 < n)
    {I : Mat_100 fun _ : κ => n} {x : ℕ} (hI : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ x)
    (hQ : Q ∈ weight_filtration_1 p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - relation_term_weight_2 p I)) ∈ weight_filtration_1 p _ K 1 (n * a * (x - finrank_adjoin_le_card_of_galois_labels p 1 I)) := by
  have hL := multi_index_weight_le_1 hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine mem_weight_filtration_mono_2 (le_of_eq ?_) (pow_mem_weight_filtration_4 hQ _)
  push_cast [hL, weight_at_one, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end products_of_length_le

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem sum_variable_degree_estimate {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (h_loc_16210 : IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ≠ 0) {b : ℕ} {A : IntegralPolynomialModel.polynomial_coordinate_index K n
        (α ⊕ β)} (denominator_mul_height_le_prod : t ≤ b)
    (hA : A ∈ weight_filtration_1 p _ K 1 b) (hV : IntegralPolynomialModel.vanishes_on_witt_graph p K n den num A) :
    IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ^ (n * (b - t)) * polynomial_index_endomorphism p K n den num
        t A ∈
      IntegralPolynomialModel.witt_coordinate_submodule p K n t b (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (sum_indexed_witt_vector p K n (β := β) den).coeff 0 ∈
      weight_filtration_1 p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using witt_polynomial_coeff_bound (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : Mat_100 (fun _ : α ⊕ β => n) → IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) := fun I => D p K I A *
    ((sum_indexed_witt_vector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) *
      ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) with hf
  have hei_109 : IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ^ (n * (b - t)) * polynomial_index_endomorphism p K
      n den num t A =
      ∑ I ∈ bounded_adjoint_indices p (fun _ : α ⊕ β => n) t, f I := by
    rw [cleared_witt_coefficient_formula, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := multi_index_weight_le_1 hn (mem_prime_finset_iff_rank_lt.1 hI).le
    have h_ne_zero_1086 := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) denominator_mul_height_le_prod)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - relation_term_weight_2 p I) =
        n * (p ^ (n - 1) * b - relation_term_weight_2 p I) := by
      zify [denominator_mul_height_le_prod, hL, h_ne_zero_1086]
      ring
    simp only [hf, IntegralPolynomialModel.sum_variable_polynomial, sum_indexed_witt_vector]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (bounded_adjoint_spans_1 p (fun _ : α ⊕ β => n) b)
    (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t) f
  have h_loc_19742 : (bounded_adjoint_spans_1 p (fun _ : α ⊕ β => n) b).filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t) =
      bounded_adjoint_indices p _ t := by
    ext I
    rw [Finset.mem_filter, mem_weight_ball_iff, mem_prime_finset_iff_rank_lt]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast denominator_mul_height_le_prod), h⟩⟩
  rw [h_loc_19742, integral_model_sum_condition den num hn h_loc_16210 hA hV] at hsplit
  rw [hei_109, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, mem_weight_ball_iff, not_lt] at hI
  obtain ⟨h_le_1237, h_loc_24784⟩ := hI
  have hm := weighted_submodule_mul_filtration_le (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num)
      (extended_variable_polynomial p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [extended_variable_polynomial]
      · simpa [exists_monic_division_degree_bound, h, mul_assoc] using
          extended_variable_coeff_bound den num hden hnum l v.2) I
  have h_le_1422 : witt_weight_submodule_3 p K n (finrank_adjoin_le_card_of_galois_labels p 1 I) (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num) ≤
      IntegralPolynomialModel.witt_coordinate_submodule p K n t b (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).symm ▸ h_loc_24784,
      mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).symm ▸ h_le_1237⟩
  have hy := mul_mem_weight_filtration_add_2 (derivative_mem_weight_filtration_2 I hA) (multi_index_weight_le_pow hn h_le_1237 hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_le_1422 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := degree_nonneg_of_effective (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * finrank_adjoin_le_card_of_galois_labels p 1 I + ((b : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I + n * c * (b - finrank_adjoin_le_card_of_galois_labels p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (extended_variable_polynomial p K n den num) (monomial I 1) * (D p K I A *
      (sum_indexed_witt_vector p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - relation_term_weight_2 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => mem_weight_filtration_mono_2 hle (mul_mem_weight_filtration_add_2 hx hy)) hx

end ExplicitBounds_1.PolynomialDegreeBounds_1
