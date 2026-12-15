import P.ExistsChartForParameterFiber_M53953

noncomputable section

namespace w_arith.ExtensionMatrices

open NumberField Matrix w_arith.V w_arith.V.weighted_order_bound.Moc_101
open Fintype (card)

namespace subextension_degree_bound

variable {F : Type} [Field F] [NumberField F]

lemma bound_of_disjoint_prime_supports {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, w (f i) ≤ r) : w (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans (max_le (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma valuation_sum_lt_one_3 {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ i ∈ s, w (f i) < 1) : w (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans_lt (max_lt (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma linear_form_sum_cancel {Φ τ : Type} [Fintype Φ] [Fintype τ] (N : ℕ) (x : F) (hx : x ≠ 0) (ℓ : τ → F) (m : Φ → τ → ℚ)
    (e : Matrix τ τ ℚ) (γ : Φ → F) (hγ : ∀ b, ℓ b = ∑ φ, γ φ * (m φ b : F)) (a : τ) :
    ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
  have hM : ∀ φ, (((e *ᵥ m φ) a : ℚ) : F) = ∑ b, (e a b : F) * (m φ b : F) := fun φ => by
    rw [show (e *ᵥ m φ) a = ∑ b, e a b * m φ b from rfl, Rat.cast_sum]
    simp only [Rat.cast_mul]
  calc ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ b, (N : F) * (e a b : F) * ℓ b := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by rw [div_eq_iff hx]; ring
    _ = ∑ b, ∑ φ, (N : F) * (e a b : F) * (γ φ * (m φ b : F)) :=
        Finset.sum_congr rfl fun b _ => by rw [hγ b, Finset.mul_sum]
    _ = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [hM φ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

lemma le_exp_of_log_le_2 (n : ℕ) : (n : ℝ) ≤ Real.exp n := by
  linarith [Real.add_one_le_exp (n : ℝ)]

lemma abs_rat_le_one_of_not_dvd_den {w : FinitePlace F} {q : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q x : ℚ) : ℝ) ^ n) {x : ℚ} (hx : padicNorm q x ≤ 1) :
    w (x : F) ≤ 1 := by
  rw [hw]
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg x) (by exact_mod_cast hx)

lemma padic_prime_unique {w : FinitePlace F} {q q' : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q' x : ℚ) : ℝ) ^ n) (hq : w ((q : ℕ) : F) < 1) : q' = q := by
  haveI := Fact.mk q'.2
  have h := hw ((q : ℕ) : ℚ)
  rw [Rat.cast_natCast] at h
  rw [h] at hq
  have hlt : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) < 1 := by
    by_contra has_independent_restrictions
    have h1 : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) = 1 :=
      le_antisymm (by exact_mod_cast padicNorm.of_nat (p := (q' : ℕ)) (q : ℕ)) (not_lt.1 has_independent_restrictions)
    rw [h1] at hq
    simp at hq
  rw [padicNorm.nat_lt_one_iff] at hlt
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q'.2 q.2).1 hlt)

lemma padic_val_rat_eq_zero_of_norm_one {q : Nat.Primes} {x : ℚ} (hx : x ≠ 0) (h : padicNorm q x = 1) :
    padicValRat q x = 0 := by
  haveI := Fact.mk q.2
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').1 h)

end subextension_degree_bound

open subextension_degree_bound in
theorem number_field_intermediate_extension_bound : arithmetic_comparison_condition_1 := by
  intro hP F ι Φ τ _ _ _ _ _ N E Λ x ℓ f m e hN hx hf hE h_loc_23654 parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨noe_100, hloc⟩ := h_loc_23654
  obtain ⟨h_le_4971, nhds_within_eq_of_generation_bounds, hw, -⟩ := hP F
  refine ⟨fun v a l => ?_, fun q => ?_⟩
  · dsimp only
    obtain ⟨γ, hγ, h_loc_15973⟩ := (parabolic_lie_automorphism_exp_of_nilpotent_ad l).1 v
    rw [linear_form_sum_cancel N (x l) (hx l) (ℓ l) m e γ hγ a]
    have h_loc_5629 : ∀ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) ≤ N * N * Real.exp Λ := fun φ => by
      rw [map_mul, map_mul, InfinitePlace.map_natCast, InfinitePlace.map_ratCast, ← Rat.norm_cast_real,
        Real.norm_eq_abs]
      gcongr
      exacts [h_loc_15973 φ, noe_100 φ a]
    calc v (∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ))
        ≤ ∑ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) := v.1.sum_le _ _
      _ ≤ ∑ _φ : Φ, (N : ℝ) * N * Real.exp Λ := Finset.sum_le_sum fun φ _ => h_loc_5629 φ
      _ = card Φ * (N * N * Real.exp Λ) := by simp
      _ ≤ Real.exp (card Φ) * (Real.exp N * Real.exp N * Real.exp Λ) := by
        gcongr <;> exact le_exp_of_log_le_2 _
      _ = Real.exp (Λ + 2 * N + card Φ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · obtain ⟨ρ, h_loc_12641, h_loc_4894, h_ne_zero_975⟩ := hloc q
    refine ⟨ρ, h_loc_4894, fun w hwq l => ?_⟩
    dsimp only
    obtain ⟨γ, hγ, h_le_7830⟩ := (parabolic_lie_automorphism_exp_of_nilpotent_ad l).2 w
    obtain ⟨hn, hwr, -, -⟩ := hw w
    have hqw := padic_prime_unique hwr hwq
    subst hqw
    have log_height_rat_cast_le_1 : ∀ r : ℚ, padicNorm (h_le_4971 w) r ≤ 1 → w (r : F) ≤ 1 := fun r hr => abs_rat_le_one_of_not_dvd_den hwr hr
    have hint : ∀ z : ℤ, w (z : F) ≤ 1 := fun z => by
      simpa using log_height_rat_cast_le_1 z (padicNorm.of_int z)
    by_cases h_loc_22238 : h_le_4971 w ∈ E
    · refine ⟨0, by simp, fun _ => by simp, fun a => ?_⟩
      rw [linear_form_sum_cancel N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, h_loc_12641 h_loc_22238]
      simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_mul, sub_zero]
      refine bound_of_disjoint_prime_supports w _ _ zero_le_one fun φ _ => ?_
      rw [map_mul]
      refine mul_le_one₀ (h_le_7830 φ).1 (by positivity) (log_height_rat_cast_le_1 _ ?_)
      simpa [h_loc_12641 h_loc_22238] using h_ne_zero_975 φ a
    · set c : F := ∑ φ, (N : F) * γ φ * (padicValRat (h_le_4971 w) (f φ) : F) with hc
      have hN1 : w (N : F) = 1 := by
        have h := hwr (N : ℚ)
        rw [Rat.cast_natCast] at h
        haveI := Fact.mk (h_le_4971 w).2
        have : padicNorm (h_le_4971 w : ℕ) (N : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff N).2 fun hd => h_loc_22238 (hE (h_le_4971 w) hd)
        rw [h, this]; simp
      refine ⟨c, ?_, fun hxl => ?_, fun a => ?_⟩
      · refine bound_of_disjoint_prime_supports w _ _ zero_le_one fun φ _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (h_le_7830 φ).1 (by positivity) (hint _)
      · refine valuation_sum_lt_one_3 w _ _ fun φ _ => ?_
        rcases (h_le_7830 φ).2 hN1 hxl with h1 | h1
        · have h2 : padicNorm (h_le_4971 w) (f φ) = 1 := by
            have h3 := hwr (f φ)
            rw [h1] at h3
            have h4 := (pow_eq_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg (f φ)) hn.ne').1 h3.symm
            exact_mod_cast h4
          rw [padic_val_rat_eq_zero_of_norm_one (hf φ) h2]
          simp
        · rw [map_mul, map_mul, hN1, one_mul]
          calc w (γ φ) * w (padicValRat (h_le_4971 w) (f φ) : F) ≤ w (γ φ) * 1 := by gcongr; exact hint _
            _ < 1 := by rwa [mul_one]
      · rw [linear_form_sum_cancel N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, hc, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine bound_of_disjoint_prime_supports w _ _ zero_le_one fun φ _ => ?_
        have h5 : (N : F) * γ φ * (((e *ᵥ m φ) a : ℚ) : F) - (N : F) * γ φ * (padicValRat (h_le_4971 w) (f φ) : F) *
            (ρ a : F) = (N : F) * γ φ * (((e *ᵥ m φ) a - padicValRat (h_le_4971 w) (f φ) * ρ a : ℚ) : F) := by
          push_cast; ring
        rw [h5, map_mul]
        exact mul_le_one₀ (h_le_7830 φ).1 (by positivity) (log_height_rat_cast_le_1 _ (h_ne_zero_975 φ a))

end w_arith.ExtensionMatrices
