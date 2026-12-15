module

public import P.EventuallyPosAndGe_M79016

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProductBounds
open FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

theorem normalized_gap_basis_sum_1 [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space indexed_three_by_three_matrix → Prop} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

theorem gap_basis_pos [DecidableEq ρ] [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_linear_coefficient_zero : Tendsto (fun p : ℕ × ℕ => det_scaled_evaluations_eq_smul p.2) model_lifting_principles_1 (𝓝 0) := by
  have h1 : Tendsto det_scaled_evaluations_eq_smul atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (eventually_pos_and_ge j).mono fun _ h => h.2)

theorem tendsto_model_first_at_top : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) model_lifting_principles_1 atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem le_of_eventual_error_bound {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f pair_ultrafilter (𝓝 a)) (hg : Tendsto g pair_ultrafilter (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in model_lifting_principles_1, f p ≤ g p + K * det_scaled_evaluations_eq_smul p.2 + K' / p.1) : a ≤ b := by
  have hU : (pair_ultrafilter : Filter (ℕ × ℕ)) ≤ model_lifting_principles_1 := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_linear_coefficient_zero.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendsto_model_first_at_top.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem limit_eq_of_eventually_eq_1 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f pair_ultrafilter (𝓝 a)) (hg : Tendsto g pair_ultrafilter (𝓝 b))
    (h : ∀ᶠ p in model_lifting_principles_1, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : FlatTensorRepresentation F I E)

theorem functional_univ_eq_total {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (real_matrix_index E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.prod_scaled_conjugates_eq_minpoly, Φ.kernel_eq_sum p hp, F.eval_eq_half_support_integral, half_support_integral_eq_range, half_support_integral_eq_range]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem exists_uniform_linear_error_bound (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * det_scaled_evaluations_eq_smul p.2 :=
  (planar_configuration_integral_le hE).imp fun _ h p hp => Φ.kernel_eq_sum p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem functional_coordinate_bound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (exists_valuation_adapted_coordinates E) ≤ K * det_scaled_evaluations_eq_smul p.2 := by
  obtain ⟨n, e, he⟩ := exists_additive_lp_isometry hE
  have : Nonempty (exists_valuation_adapted_coordinates E) := ⟨⟨_, left_false_membership⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.prod_scaled_conjugates_eq_minpoly p _).trans (F.eval_eq_half_support_integral _)).trans_le (planar_configuration_sum_le hE p.2 (he.nonneg_of_invariant_approximation _) he.le_last_of_mem_1)⟩

private theorem exp_log_perturbation_bound {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have hne_106 : 0 < G := hL.trans_le hG
  have analytic_polynomial_condition_of_special_linear : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos analytic_polynomial_condition_of_special_linear, abs_of_pos hne_106, div_le_one hne_106]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log analytic_polynomial_condition_of_special_linear)
    rw [div_le_iff₀' hne_106]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have height_pair_one : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left hne_106.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) analytic_polynomial_condition_of_special_linear.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem exp_normalized_bound {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hne_106 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (exp_log_perturbation_bound hL hG hK hb ht) (exp_log_perturbation_bound hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hne_106.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end Ari_102.FiniteConfigurations.FiniteProductBounds
