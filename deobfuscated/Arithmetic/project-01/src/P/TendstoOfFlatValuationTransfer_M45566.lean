import Mathlib
set_option autoImplicit false

namespace CanonicalHeights_1.P.complex_polynomial_family_condition

theorem mem_of_iterate_smul_relation {D : Type} [AddCommGroup D] (m : D → ℝ) (d W : ℝ) (m0 : ∀ a, 0 ≤ m a) (d0 : 0 ≤ d) (eventually_zero_of_wronskian_eq_zero : 0 ≤ W)
    (fin : ∀ a, (Set.range fun n : ℕ => m (n • a)).Finite) (h : ∀ a, d * m a ^ 4 ≤ W * m (2 • a)) (a : D) : d * m a ^ 3 ≤ W := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.exists_max_image _ id (fin a) ⟨_, 0, rfl⟩
  have h1 : m a ≤ m (n • a) := hn _ ⟨1, by simp⟩
  have h2 : m (2 • n • a) ≤ m (n • a) := hn _ ⟨2 * n, by simp [mul_smul]⟩
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (m0 a) h1 3) d0) ?_
  rcases (m0 (n • a)).eq_or_lt with e | p
  · rw [← e]; simpa using eventually_zero_of_wronskian_eq_zero
  · refine le_of_mul_le_mul_right ?_ p
    rw [mul_assoc, ← pow_succ]
    exact (h _).trans (mul_le_mul_of_nonneg_left h2 eventually_zero_of_wronskian_eq_zero)

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)
theorem coordinate_derivative_of_simple_root {ζ : K} (h : IsOfFinOrder ζ) : v ζ = 1 := by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact (pow_eq_one_iff_of_nonneg (v.nonneg ζ) n0.ne').1 (by rw [← map_pow, e, map_one])

open Classical in
theorem bound_of_disjoint_prime_supports {n : ℕ} (f : Fin n → K) (M : ℝ) (M0 : 0 ≤ M) (h : ∀ j, v (f j) ≤ M) : v (∑ j, f j) ≤ (if IsNonarchimedean v then (1 : ℝ) else n) * M := by
  split_ifs with nonarchimedean_sum_le_one_mul
  · rw [one_mul]
    exact Finset.sum_induction f (fun s => v s ≤ M) (fun a b ha hb => (nonarchimedean_sum_le_one_mul a b).trans (max_le ha hb)) (by simpa using M0) fun j _ => h j
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun j _ => h j).trans_eq ?_)
    simp

theorem generated_sup_and_bound {ι : Type} [Finite ι] (X : ι → K) (d W : ℝ) (eventually_zero_of_wronskian_eq_zero : 0 ≤ W) (h : ∀ i, d * v (X i) ^ 3 ≤ W) : d * (⨆ i, v (X i)) ^ 3 ≤ W := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simpa using eventually_zero_of_wronskian_eq_zero
  | inr _ =>
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (X j))
    rw [← hi]
    exact h i

open Classical in
theorem tendsto_of_flat_valuation_transfer {ι : Type} [Fintype ι] {n : ℕ} (n0 : 0 < n) (u : (ι → K) ≃ₗ[K] ι → K) (o l : ι) (ξ : Fin n → ι → K) (ζ : Fin n → K) (s Δ : K) (W : ℝ)
    (hζ : ∀ j, IsOfFinOrder (ζ j)) (h1 : ∑ j, ζ j * ξ j o = n * s) (h2 : ∀ i ≠ o, ∑ j, ζ j * ξ j i = 0)
    (h : ∀ j, v Δ * (⨆ i, v (u (ξ j) i)) ^ 3 ≤ W) :
    v (Δ * (n * u (Pi.single o 1) l) ^ 3) * v s ^ 3 ≤ (if IsNonarchimedean v then (1 : ℝ) else n) ^ 3 * W := by
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ⨆ i, v (u (ξ j) i)
  have e : ∑ j, ζ j • ξ j = (n * s) • (Pi.single o 1 : ι → K) := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i = o
    · rw [hi]; simpa using h1
    · simpa [hi] using h2 i hi
  have e2 : ∑ j, ζ j * u (ξ j) l = n * u (Pi.single o 1) l * s := by
    have := congrFun (congrArg u e) l
    rw [map_sum, map_smul, Finset.sum_apply] at this
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [this]; ring
  have spe_100 := bound_of_disjoint_prime_supports v (fun j => ζ j * u (ξ j) l) _ (Real.iSup_nonneg fun _ => v.nonneg _) fun j => by
    rw [map_mul, coordinate_derivative_of_simple_root v (hζ j), one_mul]
    exact le_trans (Finite.le_ciSup_of_le (f := fun i => v (u (ξ j) i)) l le_rfl) (hj j)
  rw [e2] at spe_100
  have wei_121 : 0 ≤ (if IsNonarchimedean v then (1 : ℝ) else n) := by split_ifs <;> positivity
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.nonneg _) spe_100 3) (v.nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j₀) (pow_nonneg wei_121 3)

theorem exists_exponential_counting_parameters {n N N' : ℕ} {h c H : ℝ} (n0 : 0 < n) (l : n ≤ N) (l' : N ≤ N') (c0 : 0 ≤ c) (cH : c ≤ H)
    (e : ((3 : ℕ) : ℝ) * h ≤ Real.log ((n ^ 3 * N : ℕ) : ℝ) + N * c + c) : h ≤ N' * (H + 1) := by
  have a0 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have a1 : (n : ℝ) ≤ N := by exact_mod_cast l
  have a2 : (N : ℝ) ≤ N' := by exact_mod_cast l'
  have evr_100 : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) a1
  have blm_100 : Real.log N ≤ N / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N / 2 by linarith)
    have h2 := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    rw [Real.log_div (by linarith) two_ne_zero] at h1
    linarith
  push_cast at e
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at e
  push_cast at e
  have def_100 : (N : ℝ) * c ≤ N' * H := mul_le_mul a2 cH c0 (by linarith)
  have par_102 : c ≤ N * c := le_mul_of_one_le_left c0 (by linarith)
  nlinarith

end CanonicalHeights_1.P.complex_polynomial_family_condition
