module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

private theorem abs_sub_sum_pow_le {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have h_loc_5629 : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have h_mem_1918 : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) h_mem_1918 _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact h_loc_5629 i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem multivariate_bound_holds_1 (A : ℕ → ℕ) : linear_system_bound_of_elimination A := by
  intro h_loc_9872 h_loc_12504 s L D H q C C' b hq h_mem_18 hC hC' hb n z hme_100
  obtain ⟨n', z₁, h_loc_10622, hn'⟩ := h_loc_9872 s L D H q C C' b hq h_mem_18 hC hC' hb n z hme_100
  obtain ⟨-, -, -, -, -, -, hbound⟩ := h_loc_12504 L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := h_loc_10622 r
    simp only [w]
    linarith
  have h_loc_7434 : ∀ r, |w r| ≤ (polynomial_family_height_budget A s L H : ℤ) := fun r => by
    have := abs_sub_sum_pow_le H (polynomial_family_degree A s L H) q (C r) (b r) n' h_mem_18 (hC r) (hb r) hn'
    simp only [w, polynomial_family_height_budget]
    push_cast
    exact this
  obtain ⟨z', hz', h_arg_13066⟩ := hbound w (polynomial_family_height_budget A s L H) h_loc_7434 ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (h_arg_13066 d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold linear_system_bound
    omega
  · have hle : matrix_entry_bound_2 L H + L * matrix_entry_bound_2 L H * (polynomial_family_height_budget A s L H + D * (H + 1) *
        matrix_entry_bound_2 L H) ≤ linear_system_bound A s L D H := by
      unfold linear_system_bound
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end w_arith.Roth_1.Subspace_1
