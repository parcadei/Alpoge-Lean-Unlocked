import P.RadicalModuleHypotheses_M20782

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
namespace ProjectiveVarieties_1
namespace ExponentialCountingBounds
theorem exists_exponential_counting_parameters {D P : ℝ} {t c₁ c₂ k : ℕ} (d : 1 ≤ D) (p : 1 ≤ P) (h : (t : ℝ) ≤ c₁ * D ^ c₁) (hk : c₂ + (c₁ + c₁ + 1) * c₂ ≤ k) :
    c₂ * (t * P * D) ^ c₂ ≤ Real.exp (1 + Real.log P + Real.log D) ^ k := by
  rw [Real.exp_add, Real.exp_add, Real.exp_log (one_pos.trans_le p), Real.exp_log (one_pos.trans_le d), mul_assoc, mul_assoc]
  have e := Real.add_one_le_exp 1
  have a : D ≤ P * D := le_mul_of_one_le_left (by linarith) p
  have b : 2 * (P * D) ≤ Real.exp 1 * (P * D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  generalize Real.exp 1 * (P * D) = E at b ⊢
  generalize P * D = Q at a b ⊢
  have n : ∀ m : ℕ, (m : ℝ) ≤ E ^ m := fun m =>
    (show (m : ℝ) ≤ 2 ^ m by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) m)
  have inverse_matrix_relations : 0 ≤ E := by linarith
  have padic_field_derivation : 0 ≤ D := by linarith
  have entry_condition : 0 ≤ Q := by linarith
  have x : t * Q ≤ E ^ (c₁ + c₁ + 1) := by
    rw [pow_succ, pow_add]
    exact mul_le_mul (h.trans (mul_le_mul (n _) (pow_le_pow_left₀ padic_field_derivation (by linarith) _) (by positivity) (by positivity))) (by linarith) entry_condition
      (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith) hk)
  rw [pow_add, pow_mul]
  exact mul_le_mul (n _) (pow_le_pow_left₀ (by positivity) x _) (by positivity) (by positivity)
end ExponentialCountingBounds

theorem szpiro_of_ideal_bound : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → number_field_valuation_bound_1 → projective_ideal_eq_bot_or_cone_presentation → absolute_value_sum_dedekind_condition → ∀ a b, 0 < a → ideal_parameter_bound a b → Szpiro_1 a b := by
  intro B sh admissible_polynomial_family_estimate exists_congruent_lift_of_small_coordinates gb a b a0 map_tensor_action_1 N n d r
  choose c₁ h₁ using fun s => gb s N n d a b r a0
  choose c₂ h₂ using fun s => map_tensor_action_1 s N n d r
  refine ⟨r * (∑ s ∈ Finset.range (SmoothHypersurfaces_1.bounded_family_indices N d).card, (c₂ s + (c₁ s + c₁ s + 1) * c₂ s) : ℕ), fun K _ _ hr S I h ln transfer_invariant_valuation_predicate => ?_⟩
  have nz : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ => mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  have P0 : 0 < ∏ v ∈ S, Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 nz)
  have scaled_corrections_mem_valuation_subring : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 P0
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have eta_100 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) = Real.log (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := by
    rw [Nat.cast_prod, Real.log_prod]
    exact fun v wed_100 => Nat.cast_ne_zero.2 (nz v wed_100)
  have h_loc_19327 := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg scaled_corrections_mem_valuation_subring)) (Real.log_nonneg D1)
  rw [eta_100]
  rcases exists_congruent_lift_of_small_coordinates N n d a b K I a0 h ln with z | ⟨s, hs, F, symmetric_shear_conjugation, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) h_loc_19327)
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ s K hr S F symmetric_shear_conjugation h transfer_invariant_valuation_predicate
  obtain ⟨g1, e1⟩ := ((admissible_polynomial_family_estimate s N n d a b K F).1 symmetric_shear_conjugation).1 g
  obtain ⟨g2, e2⟩ := ((admissible_polynomial_family_estimate s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ s K hr _ _ (mul_pos t0 P0) g2 fl
  obtain ⟨lift_compatibility_of_intertwining, spe_100⟩ := ((admissible_polynomial_family_estimate s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at spe_100
  obtain ⟨e, -, he⟩ := (B.exists_ratio_generators s N d).1
  refine ⟨g * g', Set.range (exists_ratio_generators d (matrix_action_on_polynomial g'.val (C (u : K) * matrix_action_on_polynomial g.val F))), fun f => by rw [← spe_100]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨lift_compatibility_of_intertwining.nice.1.1 β, fun α => ?_⟩
  have nb := ExponentialCountingBounds.exists_exponential_counting_parameters D1 scaled_corrections_mem_valuation_subring ht (Finset.single_le_sum (f := fun s => c₂ s + (c₁ s + c₁ s + 1) * c₂ s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hs))
  rw [← Nat.cast_mul] at nb
  have := (sh K _).2.1 _ (one_le_pow₀ (Real.one_le_exp h_loc_19327)) ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩
  rwa [hr, Real.log_pow, Real.log_exp, ← mul_assoc, ← he] at this
end ProjectiveVarieties_1
