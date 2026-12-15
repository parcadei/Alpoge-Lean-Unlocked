module
public import P.IdealHeightCondition_M68782

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial Finset Filter

private theorem eval_univariate_embedding (f : ℤ[X]) (x : Fin 1 → ℤ) :
    MvPolynomial.eval x (univariate_to_mv_polynomial f) = f.eval (x 0) := by
  rw [univariate_to_mv_polynomial, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X,
    show (MvPolynomial.eval x).comp (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)) = RingHom.id ℤ
      from RingHom.ext_int _ _, Polynomial.eval₂_id]

private theorem card_filter_fin_one_interval (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) (P : (Fin 1 → ℤ) → Prop) (Q : ℤ → Prop)
    {hP : DecidablePred P} {hQ : DecidablePred Q} (hPQ : ∀ x, P x ↔ Q (x 0)) :
    #{x ∈ Icc a b | P x} = #{m ∈ s | Q m} := by
  refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨(hs _).2 ⟨Pi.le_def.1 hx.1.1 0, Pi.le_def.1 hx.1.2 0⟩, (hPQ x).1 hx.2⟩
  · intro x _ y _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm' := (hs m).1 hm.1
    refine ⟨fun _ => m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, (hPQ _).2 hm.2⟩
    · rw [Subsingleton.elim i 0]
      exact hm'.1
    · rw [Subsingleton.elim i 0]
      exact hm'.2

private theorem card_icc_fin_one (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) : #(Icc a b) = #s := by
  classical
  simpa using card_filter_fin_one_interval a b s hs (fun _ => True) (fun _ => True) (hP := inferInstance)
    (hQ := inferInstance) (fun _ => Iff.rfl)

private theorem modulus_bound_of_univariate_embedding (f : ℤ[X]) (q : ℕ) :
    polynomial_level_complexity (univariate_to_mv_polynomial f) q = polynomial_modulus_bound f q := by
  unfold polynomial_level_complexity polynomial_modulus_bound
  rw [card_filter_fin_one_interval _ _ ((range q).map Nat.castEmbedding) ?_ _
      (fun m => (q : ℤ) ∣ f.eval m) (fun x => by rw [eval_univariate_embedding]),
    Finset.filter_map, Finset.card_map]
  · rfl
  · intro m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Pi.zero_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro h
      exact ⟨m.toNat, by omega, by omega⟩

private theorem prime_count_of_univariate_embedding (f : ℤ[X]) (k : ℕ) :
    polynomial_coefficient_norm (univariate_to_mv_polynomial f) k = polynomial_density f k := by
  unfold polynomial_coefficient_norm poly_growth_bound polynomial_prime_weight polynomial_density
  simp only [modulus_bound_of_univariate_embedding, mul_one]

private theorem embedded_polynomial_admissible (f : ℤ[X]) (hf : admissible_integer_polynomial f) :
    polynomial_admissibility (univariate_to_mv_polynomial f) := by
  intro η hη δ hδ
  obtain ⟨z, X₀, hX⟩ := hf (η / 2) (by positivity) δ hδ
  refine ⟨z, max X₀ 2, fun X hX' a b hab => ?_⟩
  obtain ⟨ha, hb, h_le_8100⟩ := hab 0
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX'
  have h_le_720 : 0 ≤ X ^ η := Real.rpow_nonneg (by linarith) _
  have hba : 0 ≤ b 0 - a 0 := by exact_mod_cast le_trans h_le_720 h_le_8100
  set H : ℕ := (b 0 - (a 0 - 1)).toNat with hH
  have h_le_2911 : (H : ℤ) = b 0 - (a 0 - 1) := Int.toNat_of_nonneg (by omega)
  have h_loc_9877 : (H : ℝ) = (b 0 : ℝ) - a 0 + 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) h_le_2911
    push_cast at this
    linarith
  have ten_101 : (X + 1) ^ (η / 2) ≤ X ^ η := by
    have hsq : (X ^ 2) ^ (η / 2) = X ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [← hsq]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
  have h_loc_18314 := hX (X + 1) (by linarith [le_max_left X₀ 2]) (a 0 - 1) H
    (by push_cast; linarith) (by push_cast; rw [h_loc_9877]; linarith)
    (by push_cast at h_le_8100; rw [h_loc_9877]; linarith)
  have hs : ∀ m, m ∈ Ioc (a 0 - 1) (a 0 - 1 + H) ↔ a 0 ≤ m ∧ m ≤ b 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc a b) = H := by
    rw [card_icc_fin_one a b _ hs, Int.card_Ioc]
    omega
  unfold integer_pair_poly_bound
  rw [card_filter_fin_one_interval a b _ hs _ (fun m => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m)
    (fun x => by rw [eval_univariate_embedding]), hcard]
  exact h_loc_18314

private theorem eventually_log_power_bounds_1 (η X₀ : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, X₀ ≤ 2 * (N : ℝ) ∧ (2 : ℝ) ^ (η / 2) + 1 ≤ (N : ℝ) ^ (η / 2) :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_ge_atTop X₀).and
    (((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)

private theorem univariate_condition_of_embedded_condition (f : ℤ[X]) (k : ℕ)
    (hF : polynomial_box_count_asymptotic (univariate_to_mv_polynomial f) k) : short_interval_power_free_asymptotic f k := by
  intro η hη δ hδ
  obtain ⟨X₀, hX⟩ := hF (η / 2) (by positivity) δ hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (eventually_log_power_bounds_1 η X₀ hη)
  refine ⟨N₀, fun N H hN h_loc_1383 hHN => ?_⟩
  obtain ⟨h_loc_7281, h_loc_15676⟩ := hN₀ N hN
  have h_loc_2071 : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have lie_103 : (0 : ℝ) ≤ N := N.cast_nonneg
  have mem_base_of_mem_dvr_localizations : 1 ≤ (N : ℝ) ^ (η / 2) := by
    have : (0 : ℝ) < 2 ^ (η / 2) := by positivity
    linarith
  have hsq : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add' lie_103 (by positivity)]
    ring_nf
  have hmul : (2 * (N : ℝ)) ^ (η / 2) = (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
    Real.mul_rpow (by norm_num) lie_103
  have h_le_5128 : integer_vector_approximation (2 * (N : ℝ)) (η / 2) (fun _ : Fin 1 => (N : ℤ) + 1)
      (fun _ : Fin 1 => (N : ℤ) + H) := by
    intro i
    refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
    push_cast
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_right h_loc_15676 (by linarith : (0 : ℝ) ≤ (N : ℝ) ^ (η / 2))]
  have key := hX (2 * N) h_loc_7281 _ _ h_le_5128
  have hs : ∀ m, m ∈ Ioc (N : ℤ) (N + H) ↔
      (fun _ : Fin 1 => (N : ℤ) + 1) 0 ≤ m ∧ m ≤ (fun _ : Fin 1 => (N : ℤ) + H) 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc (fun _ : Fin 1 => (N : ℤ) + 1) (fun _ => (N : ℤ) + H)) = H := by
    rw [card_icc_fin_one _ _ _ hs, Int.card_Ioc]
    omega
  unfold substitution_size at key
  rw [card_filter_fin_one_interval _ _ _ hs _ (fun m => integer_degree_condition_1 k (f.eval m))
    (fun x => by rw [eval_univariate_embedding]), hcard,
    prime_count_of_univariate_embedding] at key
  exact key

theorem multivariate_polynomial_estimate_7 : univariate_admissibility_and_order_transfer := fun f =>
  ⟨embedded_polynomial_admissible f, fun k _ => univariate_condition_of_embedded_condition f k⟩

end Corollaries_1
