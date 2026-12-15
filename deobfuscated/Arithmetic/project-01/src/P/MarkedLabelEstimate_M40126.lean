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
      prime_bound_finset_combination L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ rational_family_comparison (H ^ k) (R P) (eval_section_eq_edge_sum marked_label fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem marked_label_estimate [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (co_mul_vec_eq_map_of_real_mul_vec : position_transfer_condition pos hm h)
    (hu : 300 ≤ u) (h_loc_16021 : 0 < J) (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : marked_label_height_condition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → IntegralityAndDegreeGrowthBounds (κ * h) k}
    (hτ : τ ∈ local_derivation_defect_le (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (EquivariantResidueModel (κ * h) → Fin (u * k + 1)) → (Moc_101 (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, bal_100 L (τ 0) = ∑ P, R P ∧
      ∀ P, rational_family_comparison ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ rescale_ultrascale) (R P)) (exists_uniform_valuation_bound_of_is_algebraic n (exists_uniform_valuation_bound_of_is_algebraic β (position_index_family pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : EquivariantResidueModel (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => exists_biquadratic_expansion fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [bal_100, hsum, expansion_sum_over_choices]
  · refine rational_family_comparison.functional_comparison_of_tensor_comparison (equivariant_residue_model_bound hpos co_mul_vec_eq_map_of_real_mul_vec _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (mul_le_pow_add _ n β).1
    have h_loc_1921 := residue_model_sum_bound hu h_loc_16021 blo_104 hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := logarithmic_parameter_estimate (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using h_loc_1921)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have hle_121 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_expansion_le_prod_sum_abs _ x
      _ ≤ ∏ _s : EquivariantResidueModel (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem adjoint_spectral_estimate_1 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (co_mul_vec_eq_map_of_real_mul_vec : position_transfer_condition pos hm h)
    (hu : 300 ≤ u) (h_loc_16021 : 0 < J) (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : marked_label_height_condition u J L H) {e b : ℝ}
    (hL : MatrixSplittingConditions L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    weighted_law_comparison θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (exists_uniform_valuation_bound_of_is_algebraic n (push hm (exists_finite_coordinates_of_rel_prime κ (Fin (2 ^ u))))) (exists_uniform_valuation_bound_of_is_algebraic n (exists_uniform_valuation_bound_of_is_algebraic β (position_index_family pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, int_109⟩ := exists_dual_tangent_expansion L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := power_bound_reindex_product (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : local_derivation_defect_le (κ * h) k 1 A A => marked_label_estimate hpos hh co_mul_vec_eq_map_of_real_mul_vec hu h_loc_16021 blo_104 hH hβ hk hE τ.2
  let x : (Λ → Fin n → Moc_101 κ → Fin (2 ^ u)) → Moc_101 (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (rescale_ultrascale e)) i (rescale_ultrascale e)
  refine ⟨local_derivation_defect_le (κ * h) k 1 A A × (EquivariantResidueModel (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (local_derivation_defect_le (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine tensor_comparison.functional_comparison_trans ?_ (hR t.1 t.2).1
    exact tensor_comparison.sub' (fun _ w e => r e (fun i => w i (rescale_ultrascale e)) 0) fun _ => rfl
  · have h1 : exists_uniform_valuation_bound_of_is_algebraic n (push hm (exists_finite_coordinates_of_rel_prime κ (Fin (2 ^ u)))) z = exists_uniform_valuation_bound_of_is_algebraic 1 (exists_finite_coordinates_of_rel_prime (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ local_derivation_defect_le (κ * h) k 1 A A,
        (family_comparison_of_pointwise (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => bal_100 L (τ i)) (x z) : ℝ) =
        ∑ t : local_derivation_defect_le (κ * h) k 1 A A × (EquivariantResidueModel (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [family_comparison_of_pointwise, hsum τ]
    have h3 := int_109 (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem marked_label_growth_estimate [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ h, 0 < h → position_transfer_condition pos hm h) (hu : 300 ≤ u) (h_loc_16021 : 0 < J) (blo_104 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hle_101 : 1 ≤ H) (hH : marked_label_height_condition u J L H) (hL : MatrixSplittingConditions L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    tensor_growth_comparison reference_growth_scale (push hm (exists_finite_coordinates_of_rel_prime κ (Fin (2 ^ u)))) (exists_uniform_valuation_bound_of_is_algebraic β (position_index_family pos u)) := by
  refine tensor_growth_comparison.tensor_growth_of_eventual_estimates (integral_affine_transfer.exists_uniform_valuation_bound_of_is_algebraic β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg hle_101
  obtain ⟨n₁, hn₁⟩ := eventually_scaled_log_le_linear (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := eventually_quadratic_le_exp (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, h_loc_8110, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have matrix_geometry_identity : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans matrix_geometry_identity)).trans hn
  have h_le_1542 : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, h_le_3895, h_loc_4090⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have h_le_3798 : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, analytic_bound_of_normalizer_reduction⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have valuation_condition_of_analytic_hypotheses : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have h_loc_4838 : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have h_loc_15947 : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (adjoint_spectral_estimate_1 hpos hh (co_mul_vec_eq_map_of_real_mul_vec h hh) hu h_loc_16021 blo_104 hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine pow_product_le_exp_neg (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (period_series_relation (by omega) (by omega) valuation_condition_of_analytic_hypotheses).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hle_101), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end Ari_102.transcendental_curve_parameter_spec.FiniteProduct_2
