import P.ExistsSmulEqOfNeZero_M17088
import P.MatrixCompatibilityComp_M30299
import P.ThetaLevelHypotheses_M00987
import P.IsSymplecticLatticeComparison_M41904

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A B C : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}
variable {T : auxiliary_index_type (algebraic_valuation_subring (Fin g)) ≃ₗ[ℚ] auxiliary_index_type (algebraic_valuation_subring (Fin g))} {l : ℕ}

theorem IsSymplecticLatticeComparison.lift (h : TorsionUniformization_1 A X π) (z : IsSymplecticLatticeComparison π.ker T l) {γ : compatible_group_actions K} (f : ThetaLevelHypotheses A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (auxiliary_polynomial_substitution_1 a b)) = ε (auxiliary_polynomial_substitution_1 (U a) (U b))) →
      ∀ a, 8 • a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ → T.symm (sigma_linear_map (fun _ : Fin 8 => U) (T a)) - a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_loc_9025 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (rational_projection_injective fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, projection_sigma_linear_map, projection_sigma_linear_map, map_nsmul T,
      map_nsmul (proj_comp_smul_add i), hy]
  · obtain ⟨x, rfl⟩ := exists_smul_eq_of_ne_zero (m := 8) (by decide) x
    exact hy x ▸ h_loc_9025 x q
  obtain ⟨x, rfl⟩ := exists_smul_eq_of_ne_zero (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (mem_adjoint_representation_of_integral_pairing fun w p => by
      simpa only [auxiliary_substitution_eq_1, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := exists_smul_eq_of_ne_zero c0 b
  have evr_100 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.exists_theta_mem_mul_with_smul_identity _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, evr_100⟩)
  rw [← hs, ← map_nsmul] at evr_100
  have tez_100 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl evr_100)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, wed_100⟩ := exists_smul_eq_of_ne_zero (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := PolynomialSystems.auxiliary_substitution_mem (k₁ (u1 x1)) (k₁ tez_100)
  obtain ⟨z₂, e₂⟩ := PolynomialSystems.auxiliary_substitution_mem (k₁ x1) (k₁ tez_100)
  obtain ⟨z₃, e₃⟩ := q _ (h_loc_9025 v (wed_100 ▸ evr_100))
  obtain ⟨h_le_817, e₄⟩ := q _ evr_100
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 evr_100)
  have e₆ : auxiliary_polynomial_substitution_1 x (c • s) = h_le_817 * (1 / 8) := by
    rw [← e₄, auxiliary_substitution_eq_1 (8 • x), map_nsmul (polynomial_index_pairing _), LinearMap.smul_apply, nsmul_eq_mul, auxiliary_substitution_eq_1]
    ring
  rw [e₆, (PolynomialSystems.theta_character_int_mul_ne_zero t _ _).1, map_zpow₀, f.2, ← (PolynomialSystems.theta_character_int_mul_ne_zero t _ _).1, ← e₆] at e₅
  have e₇ : ε (auxiliary_polynomial_substitution_1 (U x) (U (c • s)) - auxiliary_polynomial_substitution_1 x (c • s)) = 1 := mul_right_cancel₀ (PolynomialSystems.theta_character_int_mul_ne_zero t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_le_1374, e₈⟩ := (ex_double_eq_one_iff_integer _).1 ((X.dyadic_quadratic_valuation_bound.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_loc_11120 := congrArg (fun w => auxiliary_polynomial_substitution_1 x (U w - w)) wed_100
  refine ⟨z₁ - z₂ - z₃ + h_le_1374, ?_⟩
  simp only [hy]
  simp only [auxiliary_substitution_eq_1, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_loc_11120 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_loc_11120 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_loc_11120

end finite_place_sum.ControlledFiberMap

end
