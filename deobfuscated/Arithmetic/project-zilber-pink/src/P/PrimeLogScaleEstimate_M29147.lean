module
public import P.ExistsIntegralReindexing_M40210

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem prime_family_estimate.split {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    prime_family_estimate ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).nonnegative_bound_min θ, ((ha.1 P hP).1 α).expansion_sub_const θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem prime_family_estimate.swap {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : prime_family_estimate ω S n fun P => Sum.elim (a P) (a' P)) :
    prime_family_estimate ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem prime_family_estimate.prime_power_window_inl {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : prime_family_estimate ω S n fun P => Sum.elim (a P) (a' P)) :
    prime_family_estimate ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith

private theorem FlatUltrafilterModel.BaseChangeCompatibility.swap {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ}
    {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.BaseChangeCompatibility ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.BaseChangeCompatibility ω S n (fun P => Sum.elim (a' P) (a P)) (Sum.elim q' q) B e := by
  have h1 := (h.base_change_compatibility (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).exists_integral_reindexing hst (Equiv.sumComm σ σ')
  exact h1.base_change_compatibility_congr fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem FlatUltrafilterModel.BaseChangeCompatibility.prime_log_scale_estimate {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, nonnegative_function_family_bound n (a P))
    (h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (h_monic_37 : EncodingSizeBounds ω S n fun _ : Unit => Q₀) (hQ₁ : EncodingSizeBounds ω S n fun _ : Unit => Q₁)
    (hQ₂ : EncodingSizeBounds ω S n fun _ : Unit => Q₂) (hei_103 : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1)
    (h : w.BaseChangeCompatibility ω S n (fun P (β : Fin (2 ^ r)) m μ => linear_functional_bound_of_thresholds (2 * t) β (a P m μ)) (fun _ => Q₀) B e) :
    w.BaseChangeCompatibility ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => linear_functional_bound_of_thresholds t k (a P m μ)) (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.2.1
  have h_loc_23704 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_mem_1862 : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have h_le_5143 : 2 / S = 1 / S + 1 / S := by ring
  have h_le_5702 : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have exists_uniform_lattice_bound_1 : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have h_loc_13759 : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_6700
    linarith
  have hF : prime_family_estimate ω S n fun P (β : Fin (2 ^ r)) m μ => linear_functional_bound_of_thresholds (2 * t) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).linear_functional_bound_of_thresholds _ _, fun β m μ => exists_uniform_lattice_bound_1 _ (normalized_intersection_le_map _ _ _)⟩, ?_, h_le_6114⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (uniform_bound_of_special_linear h_monic_37 _) (uniform_bound_of_special_linear hQ₁ _) (fun _ => hei_103) (θ := t) (by linarith) (by linarith) (by linarith)
  have hF₁ : prime_family_estimate ω S n fun P => Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (linear_functional_bound_of_thresholds (2 * t) β (a P m μ)) t)
      (fun (β : Fin (2 ^ r)) m μ => linear_functional_bound_of_thresholds (2 * t) β (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_le_6114⟩
    · rintro (β | β)
      exacts [((ha P hP).linear_functional_bound_of_thresholds _ _).nonnegative_bound_min t, ((ha P hP).linear_functional_bound_of_thresholds _ _).expansion_sub_const t]
    · rintro (β | β) m μ
      · exact exists_uniform_lattice_bound_1 _ ((min_le_right _ _).trans h2t)
      · exact exists_uniform_lattice_bound_1 _ (tsub_le_self.trans (normalized_intersection_le_map _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (encoding_size_bounds_sum (uniform_bound_of_special_linear h_monic_37 _) (uniform_bound_of_special_linear hQ₁ _)) (uniform_bound_of_special_linear hQ₂ _)
    (by rintro (x | x); exacts [h_loc_13759, h12]) (θ := 0) (by simp; linarith) (by linarith) (by linarith)
  have h_loc_5527 := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap h_loc_5527
  have h5 := h4.drop hreg h_loc_5527.swap (encoding_size_bounds_sum (uniform_bound_of_special_linear hQ₂ _) (encoding_size_bounds_sum (uniform_bound_of_special_linear h_monic_37 _) (uniform_bound_of_special_linear hQ₁ _)))
    (by linarith) (by linarith)
  have abv_100 := h5.exists_integral_reindexing h_loc_5527.swap.prime_power_window_inl (dyadic_sum_equiv r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (linear_functional_bound_of_thresholds (2 * t) β (a P m μ)) t)
        (fun (β : Fin (2 ^ r)) m μ => linear_functional_bound_of_thresholds (2 * t) β (a P m μ) - t) x m μ - 0 =
        linear_functional_bound_of_thresholds t (dyadic_sum_equiv r x) (a P m μ) := by
    rintro P (β | β) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [dyadic_inl_val, threshold_double_even]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [dyadic_inr_val, threshold_double_odd]
  have h7 := abv_100.base_change_compatibility_congr (b := fun P (k : Fin (2 ^ (r + 1))) m μ => linear_functional_bound_of_thresholds t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((dyadic_sum_equiv r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end com_125
