import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace parameter_fiber_polynomial_representation

lemma not_dvd_of_nat_abs_lt {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma exponent_bound_of_rank_one (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : ValuativeRankOneBounds ι) (D W : ℕ) (P₀ : Prop)
    (hL : κ.valuation_weight_bound W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.coordinate_pow_mem_of_homogeneous_system D W ∧ exponent_vector_bound p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩, Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, h]
    · exact not_dvd_of_nat_abs_lt (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, h]

end parameter_fiber_polynomial_representation

open parameter_fiber_polynomial_representation in
theorem polynomial_representation_1 : parameter_fiber_polynomial_representation := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ hk h_le_2504 hI
  obtain ⟨hxu, -, differentiable_matrix_germ⟩ := hC.val_111.2 f
  obtain ⟨hy0, -, -, -⟩ := differentiable_matrix_germ j
  have hsize := hC.size
  have h_loc_10976 := hC.degree_lt
  have h_loc_17433 := hC.deg_101.2.2.2.1 f
  obtain ⟨N, δ, h_le_1458, h_loc_20196, hδ, hN⟩ := exponent_bound_of_rank_one p (P.shape f) D W _ h_loc_17433 (by have := hC.g_lt_prime; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h_loc_17433.1 l
      _ = (s + r) * W := by simp
  have h_loc_21665 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_3980 : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_loc_14487 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [h_loc_14487] at hk
  have hQ : Q ∈ weight_filtration_1 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.witt_auxiliary_polynomial_of_char_p.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have h_mem_1883 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.witt_auxiliary_polynomial_of_char_p.2.2.2 _ _ N h_loc_20196)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have h_loc_84 : ∀ l a, z.u (P.shape f).real * P.exists_chart_for_parameter_fiber z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) := by
    intro l a
    simp only [SplitIndexSystem.exists_chart_for_parameter_fiber]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have h_mem_156 := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.exists_chart_for_parameter_fiber z j f) w 𝔅 I hΓ (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ h_mem_1883 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) h_loc_84 hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) h_le_2504 hI
  rw [h_le_1458] at h_mem_156
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) h_mem_156
  have hsub := (hL p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end w_arith.FixedDegree_1
