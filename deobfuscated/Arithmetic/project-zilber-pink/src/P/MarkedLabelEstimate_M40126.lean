module

public import P.ResidueModelSumBound_M62864
public import P.ExistsExponentialFiniteApproximation_M84683
import P.PeriodSeriesRelation_M07064

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteProduct_2
open finite_index_family_2

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → double_block_equiv} {hm : Moc_101 κ → Λ}
  {L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ} {H : ℝ}

def marked_label_height_condition (u J : ℕ) (L : Fin 3 → (MarkedLabel → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (MarkedLabel → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      prime_bound_finset_combination L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        rational_family_comparison (H ^ k) (R P) (eval_section_eq_edge_sum marked_label fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem marked_label_estimate [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (co_mul_vec_eq_map_of_real_mul_vec : position_transfer_condition pos hm h)
    (hu : 300 ≤ u) (h_loc_16021 : 0 < J) (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : marked_label_height_condition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → IntegralityAndDegreeGrowthBounds (κ * h) k}
    (hτ : τ ∈ local_derivation_defect_le (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (EquivariantResidueModel (κ * h) → Fin (u * k + 1)) → (Moc_101 (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      bal_100 L (τ 0) = ∑ P, R P ∧
      ∀ P, rational_family_comparison ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ rescale_ultrascale) (R P)) (exists_uniform_valuation_bound_of_is_algebraic n (exists_uniform_valuation_bound_of_is_algebraic β (position_index_family pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : EquivariantResidueModel (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => exists_biquadratic_expansion fun s => R s (P s),
    (congrArg exists_biquadratic_expansion (funext fun s => (hR s).1)).trans (expansion_sum_over_choices _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (equivariant_residue_model_bound hpos co_mul_vec_eq_map_of_real_mul_vec _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).functional_comparison_of_tensor_comparison (mul_le_pow_add _ n β).1
    have hX := residue_model_sum_bound (g := κ * h) hu h_loc_16021 blo_104 hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := logarithmic_parameter_estimate (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have hle_121 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hle_121 hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(exists_biquadratic_expansion (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_expansion_le_prod_sum_abs _ x
      _ ≤ ∏ _s : EquivariantResidueModel (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem adjoint_spectral_estimate_1 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (co_mul_vec_eq_map_of_real_mul_vec : position_transfer_condition pos hm h) (hu : 300 ≤ u) (h_loc_16021 : 0 < J) (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : marked_label_height_condition u J L H) {e b : ℝ}
    (hL : MatrixSplittingConditions L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    weighted_law_comparison θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (exists_uniform_valuation_bound_of_is_algebraic n (push hm (exists_finite_coordinates_of_rel_prime κ (Fin (2 ^ u))))) (exists_uniform_valuation_bound_of_is_algebraic n (exists_uniform_valuation_bound_of_is_algebraic β (position_index_family pos u))) := by
  obtain ⟨r, hr⟩ :=
    power_bound_reindex_product (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, int_109⟩ :=
    exists_dual_tangent_expansion L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : local_derivation_defect_le (κ * h) k 1 _ _ =>
    marked_label_estimate hpos hh co_mul_vec_eq_map_of_real_mul_vec hu h_loc_16021 blo_104 hH hβ hk hE τ.2
  refine ⟨_ × (EquivariantResidueModel (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (rescale_ultrascale e)) j (rescale_ultrascale e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (rescale_ultrascale e)) j (rescale_ultrascale e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (tensor_comparison.sub' (fun _ (w : Fin n → Moc_101 κ → Fin (2 ^ u)) e => r e (fun j => w j (rescale_ultrascale e)) 0)
      fun _ => rfl).functional_comparison_trans ((hR i.1).2 i.2).1
  · have h1 := int_109 fun e => r e fun j => x (hm (rescale_ultrascale e)) j (rescale_ultrascale e)
    rw [one_mul, ← sum_coe_sort (s := local_derivation_defect_le (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (exists_uniform_valuation_bound_of_is_algebraic n (push hm (exists_finite_coordinates_of_rel_prime κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [family_comparison_of_pointwise, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem marked_label_growth_estimate [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ h, 0 < h → position_transfer_condition pos hm h) (hu : 300 ≤ u) (h_loc_16021 : 0 < J)
    (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hle_101 : 1 ≤ H) (hH : marked_label_height_condition u J L H) (hL : MatrixSplittingConditions L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    tensor_growth_comparison reference_growth_scale (push hm (exists_finite_coordinates_of_rel_prime κ (Fin (2 ^ u)))) (exists_uniform_valuation_bound_of_is_algebraic β (position_index_family pos u)) := by
  refine tensor_growth_comparison.tensor_growth_of_eventual_estimates (integral_affine_transfer.exists_uniform_valuation_bound_of_is_algebraic β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := eventually_scaled_log_le_linear (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := eventually_quadratic_le_exp (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, h_loc_8110, h_le_7173, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have matrix_geometry_identity : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have h_le_6398 : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have h_le_8523 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right h_loc_8110 (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have integral_finset : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have finite_group_eq : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at integral_finset finite_group_eq
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have h_loc_18083 : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have val_151 : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have valuation_condition_of_analytic_hypotheses : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have prime_measure_eq_4 : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at val_151 valuation_condition_of_analytic_hypotheses prime_measure_eq_4
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast h_le_7173.trans h_le_6398
  refine (adjoint_spectral_estimate_1 hpos hh (co_mul_vec_eq_map_of_real_mul_vec h hh) hu h_loc_16021 blo_104 hH hL hβ val_151 (by omega) hE θ).mono ?_ ?_ ?_
  · refine pow_product_le_exp_neg (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast val_151) integral_finset (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (period_series_relation (by omega) (by omega) prime_measure_eq_4).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg hle_101)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans h_le_6398))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end Ari_102.transcendental_curve_parameter_spec.FiniteProduct_2
