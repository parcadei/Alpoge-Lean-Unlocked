module

public import P.EventuallyPosAndGe_M79016

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProductBounds
open FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

theorem normalized_gap_basis_sum_1 [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space indexed_three_by_three_matrix → Prop} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

theorem gap_basis_pos [DecidableEq ρ] [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem tendsto_linear_coefficient_zero : Tendsto (fun p : ℕ × ℕ => det_scaled_evaluations_eq_smul p.2) model_lifting_principles_1 (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [det_scaled_evaluations_eq_smul, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (eventually_pos_and_ge j).mono fun p hp => hp.2)

theorem tendsto_model_first_at_top : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) model_lifting_principles_1 atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem le_of_eventual_error_bound {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f pair_ultrafilter (𝓝 a))
    (hg : Tendsto g pair_ultrafilter (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in model_lifting_principles_1, f p ≤ g p + K * det_scaled_evaluations_eq_smul p.2 + K' / p.1) : a ≤ b := by
  have hle : (pair_ultrafilter : Filter (ℕ × ℕ)) ≤ model_lifting_principles_1 := Ultrafilter.of_le model_lifting_principles_1
  have h1 := (hg.add ((tendsto_linear_coefficient_zero.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop tendsto_model_first_at_top |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem limit_eq_of_eventually_eq_1 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f pair_ultrafilter (𝓝 a))
    (hg : Tendsto g pair_ultrafilter (𝓝 b)) (h : ∀ᶠ p in model_lifting_principles_1, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le model_lifting_principles_1 h)

variable (Φ : FlatTensorRepresentation F I E)

theorem functional_univ_eq_total {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (real_matrix_index E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.prod_scaled_conjugates_eq_minpoly, Flat.eval_eq_half_support_integral, Φ.kernel_eq_sum p hp, half_support_integral_eq_range, half_support_integral_eq_range]
  congr 1
  ext
  simp

theorem exists_uniform_linear_error_bound (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * det_scaled_evaluations_eq_smul p.2 := by
  obtain ⟨K, hK⟩ := planar_configuration_integral_le hE
  exact ⟨K, fun p hp => by rw [Φ.kernel_eq_sum p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem functional_coordinate_bound (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (exists_valuation_adapted_coordinates E) ≤ K * det_scaled_evaluations_eq_smul p.2 := by
  obtain ⟨n, e, he⟩ := exists_additive_lp_isometry hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (exists_valuation_adapted_coordinates E) := ⟨⟨_, left_false_membership⟩⟩
  rw [Φ.prod_scaled_conjugates_eq_minpoly, Flat.eval_eq_half_support_integral]
  exact planar_configuration_sum_le hE p.2 (he.nonneg_of_invariant_approximation _) he.le_last_of_mem_1

private theorem exp_log_perturbation_bound {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have hne_106 : 0 < G := hL.trans_le hG
  have analytic_polynomial_condition_of_special_linear : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos analytic_polynomial_condition_of_special_linear, abs_of_pos hne_106, div_div, div_le_one (by positivity)]
    nlinarith
  have exh_100 : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log analytic_polynomial_condition_of_special_linear, Real.exp_le_exp, Real.exp_log analytic_polynomial_condition_of_special_linear, div_le_iff₀ hne_106]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left hne_106.le hb)) (mul_pos analytic_polynomial_condition_of_special_linear hne_106).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul exh_100
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le analytic_polynomial_condition_of_special_linear.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem exp_normalized_bound {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hne_106 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (exp_log_perturbation_bound hL hG hK hb ht) (exp_log_perturbation_bound hL hG hK hb' ht'))
      _ = _ := by ring
  have abv_100 := mul_nonneg hne_106.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end Ari_102.FiniteConfigurations.FiniteProductBounds
