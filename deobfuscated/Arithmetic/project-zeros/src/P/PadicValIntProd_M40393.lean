module

public import P.IndexedAuxiliaryPolynomial_M67033
public import P.RelEqMapAddKernel_M41945

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

theorem padic_val_int_prod (ℓ : Nat.Primes) {σ : Type} (s : Finset σ) (f : σ → ℤ)
    (hf : ∀ x ∈ s, f x ≠ 0) : padicValInt ℓ (∏ x ∈ s, f x) = ∑ x ∈ s, padicValInt ℓ (f x) := by
  classical
  haveI := Fact.mk ℓ.2
  revert hf
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    padicValInt.mul (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
    ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem padic_val_int_pow_1 (ℓ : Nat.Primes) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a ^ n) = n * padicValInt ℓ a := by
  have h := padic_val_int_prod ℓ (Finset.range n) (fun _ => a) (fun _ _ => ha)
  simpa [Finset.prod_const, Finset.card_range] using h

theorem padic_val_int_neg (ℓ : Nat.Primes) (a : ℤ) : padicValInt ℓ (-a) = padicValInt ℓ a := by
  simp [padicValInt]

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem node_sub_ne_zero {v w : Fin k} (h : v ≠ w) : F.node v - F.node w ≠ 0 :=
  sub_ne_zero.2 (F.inj.ne h)

theorem weierstrass_discriminant_identity (v : Fin k) :
    F.scaled_ball_mean_le_integral v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  unfold IntegralNodeData.scaled_ball_mean_le_integral IntegralNodeData.indexed_int_polynomial
  rw [Polynomial.eval_prod]
  simp

theorem node_product_prior (b : ℕ) (m : Fin k) :
    (indexed_integer_polynomial F b m).coeff 0 =
      ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (F.node m - F.node w) ^ b := by
  unfold indexed_integer_polynomial
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

theorem aux_factor_constant_ne_zero (b : ℕ) (m : Fin k) : (indexed_integer_polynomial F b m).coeff 0 ≠ 0 := by
  rw [node_product_prior]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    pow_ne_zero _ (node_sub_ne_zero F (ne_of_gt (Finset.mem_filter.1 hw).2))

theorem padic_val_aux_constant (ℓ : Nat.Primes) (b : ℕ) :
    ∑ m, (padicValInt ℓ ((indexed_integer_polynomial F b m).coeff 0) : ℝ) =
      (b / 2 : ℝ) * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) := by
  classical
  set g : Fin k → Fin k → ℝ := fun v w => (padicValInt ℓ (F.node v - F.node w) : ℝ) with hg
  have hsym : ∀ v w, g v w = g w v := fun v w => by
    simp only [hg]
    rw [← neg_sub, padic_val_int_neg]
  have h1 : ∀ m, (padicValInt ℓ ((indexed_integer_polynomial F b m).coeff 0) : ℝ) =
      b * ∑ w, if w < m then g m w else 0 := by
    intro m
    have eva_108 : ∀ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m),
        (F.node m - F.node w) ^ b ≠ 0 :=
      fun w hw => pow_ne_zero _ (node_sub_ne_zero F (ne_of_gt (Finset.mem_filter.1 hw).2))
    rw [node_product_prior, padic_val_int_prod ℓ _ _ eva_108, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [padic_val_int_pow_1 ℓ (node_sub_ne_zero F (ne_of_gt hw))]
      push_cast
      rfl
    · simp
  have h2 : ∀ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) = ∑ w, if w ≠ v then g v w else 0 := by
    intro v
    rw [weierstrass_discriminant_identity F v, padic_val_int_prod ℓ _ _
      (fun w hw => node_sub_ne_zero F (Finset.ne_of_mem_erase hw).symm), Nat.cast_sum,
      ← Finset.filter_ne', Finset.sum_filter]
  have hsplit : ∀ v w, (if w ≠ v then g v w else 0) =
      (if w < v then g v w else 0) + (if v < w then g v w else 0) := by
    intro v w
    rcases lt_trichotomy w v with h | h | h
    · simp [h, h.ne, (not_lt.2 h.le)]
    · subst h
      simp
    · simp [h, h.ne', (not_lt.2 h.le)]
  have h3 : ∑ v, ∑ w, (if w ≠ v then g v w else 0) =
      2 * ∑ m, ∑ w, (if w < m then g m w else 0) := by
    have hc : ∑ v, ∑ w, (if v < w then g v w else 0) = ∑ v, ∑ w, (if w < v then g v w else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hsym]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hc]
    ring
  rw [Finset.sum_congr rfl (fun m _ => h1 m), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun v _ => h2 v), h3]
  ring

theorem indexed_aux_polynomial_factor {b i : ℕ} (pri_105 : b ≤ i) (m : Fin k) : indexed_auxiliary_polynomial_1 F i m = indexed_integer_polynomial F b m * local_integer_polynomial F b i m := by
  classical
  have hQ : indexed_auxiliary_polynomial_1 F i m =
      ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ i := by
    unfold indexed_auxiliary_polynomial_1 IntegralNodeData.indexed_int_polynomial
    rw [Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.C_sub]
    ring
  rw [hQ]
  unfold indexed_integer_polynomial local_integer_polynomial
  rw [← Finset.filter_ne']
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases lt_trichotomy w m with h | h | h
  · simp only [if_pos h, if_pos h.ne]
    rw [← pow_add, Nat.add_sub_cancel' pri_105]
  · subst h
    simp
  · simp only [if_pos h.ne', if_neg (not_lt.2 h.le)]
    rw [one_mul]

theorem exists_truncated_inverse (ℓ : Nat.Primes) {b i : ℕ} (pri_105 : b ≤ i) (hi : i ≤ 2 * F.local_pair_relation) (m : Fin k) :
    ∃ f' : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ (padicValInt ℓ c : ℝ) ≤ F.prime_coordinate_weight_2 ℓ m ∧
      ∀ j < b, (local_integer_polynomial F b i m * f').coeff j = if j = 0 then c else 0 := by
  classical
  set exists_continuous_polynomial_divided_difference : {w : Fin k // w ≠ m} → ℤ := fun s => F.node m - F.node s.1 with h_diff_20
  have h_loc_4993 : ∀ s, exists_continuous_polynomial_divided_difference s ≠ 0 := fun s => node_sub_ne_zero F s.2.symm
  set n : {w : Fin k // w ≠ m} → ℕ := fun s => if s.1 < m then i - b else i with hn
  obtain ⟨f', hf'⟩ := product_coeff_at_zero exists_continuous_polynomial_divided_difference h_loc_4993 n b
  have hq : local_integer_polynomial F b i m = ∏ s, (Polynomial.X + Polynomial.C (exists_continuous_polynomial_divided_difference s)) ^ n s := by
    unfold local_integer_polynomial
    exact Finset.prod_subtype _ (fun w => by simp) _
  refine ⟨f', ∏ s, exists_continuous_polynomial_divided_difference s ^ (n s + b),
    Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (h_loc_4993 s), ?_, ?_⟩
  · have hd : F.scaled_ball_mean_le_integral m = ∏ s : {w : Fin k // w ≠ m}, exists_continuous_polynomial_divided_difference s := by
      rw [weierstrass_discriminant_identity F m]
      exact Finset.prod_subtype _ (fun w => by simp) _
    rw [padic_val_int_prod ℓ _ _ (fun s _ => pow_ne_zero _ (h_loc_4993 s))]
    unfold IntegralNodeData.prime_coordinate_weight_2
    rw [hd, padic_val_int_prod ℓ _ _ (fun s _ => h_loc_4993 s)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [padic_val_int_pow_1 ℓ (h_loc_4993 s)]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : n s + b ≤ 2 * (2 * F.local_pair_relation) := by
      simp only [hn]
      split_ifs <;> omega
    exact_mod_cast this
  · intro j hj
    rw [hq]
    exact hf' j hj

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors
