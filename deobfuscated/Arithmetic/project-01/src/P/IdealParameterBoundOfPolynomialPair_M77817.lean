import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M37412

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.PolynomialGrowth (weighted_norm_bound valuation_factors_eq_one)

namespace PolynomialHeightBounds
variable {K : Type} [Field K] {H H' : ℝ} {x : K}

theorem mono (h : Pol_100 H x) (l : H ≤ H') : Pol_100 H' x := ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩

theorem ex [NumberField K] (x : K) : ∃ m : ℕ, Pol_100 m x := by
  obtain ⟨y, frame_residual, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨B, hB⟩ := (Set.finite_range fun ι : K →+* ℂ => ‖ι x‖).bddAbove
  refine ⟨y.natAbs + ⌈B⌉₊, ⟨y.natAbs, Int.natAbs_pos.2 frame_residual, Nat.cast_le.2 (Nat.le_add_right _ _), ?_⟩,
    fun ι => (hB ⟨ι, rfl⟩).trans ((Nat.le_ceil B).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with e | e <;> rw [e] at hy
  · rwa [Int.cast_natCast] at hy
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul] at hy
    exact neg_neg ((y.natAbs : K) * x) ▸ hy.neg

theorem all [NumberField K] {σ : Type} (F : MvPolynomial σ K) : ∃ m : ℕ, ∀ α, Pol_100 (m + 1 : ℕ) (F.coeff α) := by
  choose f hf using ex (K := K)
  refine ⟨F.support.sup (fun α => f (F.coeff α)) + f 0, fun α => mono (hf _) (Nat.cast_le.2 ?_)⟩
  by_cases h : α ∈ F.support
  · have := Finset.le_sup (f := fun α => f (F.coeff α)) h
    omega
  · rw [notMem_support_iff.1 h]
    omega

end PolynomialHeightBounds

theorem ideal_parameter_bound_of_polynomial_pair : ReductionAndAtlasHypotheses → matrix_height_of_derivative_bounds → integer_polynomial_pair_condition → ∀ a b, 0 < a → 0 < b → ideal_parameter_bound a b := by
  intro o ge re a b ha hb s N n d r
  have combine_algebra_blocks := o.matrix_action_on_polynomial
  obtain ⟨q, q0, hq⟩ := o.field_valuation_condition_17 s N d
  obtain ⟨c₁, h1⟩ := re s N n d a b r ha hb
  choose cf h1 using h1
  obtain ⟨c₂, h2⟩ := ge s N n d a b r (fun c => 2 * cf c + 1) ha hb
  obtain ⟨c₆, abv_100⟩ := o.radial_contraction_of_theta_locus.2 s N d
  obtain ⟨cm, hm⟩ : ∃ cm, ∀ c ≤ c₂, cf c ≤ cm :=
    ⟨(Finset.range (c₂ + 1)).sup cf, fun c h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have self_adjoint_lie_projection_reindex : weighted_norm_bound fun X => ((c₂ + 1 : ℕ) : ℝ) * ((q : ℝ) * (((c₁ + 1 : ℕ) : ℝ) * X ^ c₁) * X) ^ c₂ :=
    (weighted_norm_bound.const _).mul ((((weighted_norm_bound.const q).mul ((weighted_norm_bound.const _).mul (weighted_norm_bound.analytic_at_matrix_of.pow c₁))).mul weighted_norm_bound.analytic_at_matrix_of).pow c₂)
  obtain ⟨c, hc⟩ := (weighted_norm_bound.const c₆).mul (((((weighted_norm_bound.const cm).mul ((weighted_norm_bound.analytic_at_matrix_of.mul self_adjoint_lie_projection_reindex).pow cm)).add (weighted_norm_bound.const 1)).pow 2).pow c₆)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  replace h1 := fun c₀ => h1 c₀ K hr M F
  replace h2 := h2 K hr
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  generalize |(discr K : ℝ)| = Δ at h1 h2 a2 ⊢
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have a3 : (1 : ℝ) ≤ (c₁ + 1 : ℕ) * Δ ^ c₁ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast c₁.succ_pos) (one_le_pow₀ a2)
  obtain ⟨m, ⟨g, t, t0, t1, compatible_lift_of_unit_eval, sz⟩, exi_136⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ (c₁ + 1 : ℕ) * Δ ^ c₁ ∧ bounded_linear_change_condition (M * t) 1 g ∧ ∀ α, Pol_100 (m + 1 : ℕ) ((matrix_action_on_polynomial g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := PolynomialHeightBounds.all (matrix_action_on_polynomial (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, by rwa [Nat.cast_one], fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : cone_transform_condition n d a b (matrix_action_on_polynomial g.val F) := (((o.finite_field_condition_2 s N n d a b K F).1 hF).1 g).1
  obtain ⟨c₀, analytic_at_of_local_condition, h2⟩ := h2 (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) hF' fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_factors_eq_one O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := compatible_lift_of_unit_eval O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.field_valuation_condition s N n d a b K O F hF.multiadditive_extension).2.2 (hG O (valuation_factors_eq_one O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq n a b K O _ ha v1 hF' f
  obtain ⟨H, H1, scaled_pairing_coeff_square_bound⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * cf c₀ + 1) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow (by exact_mod_cast m.succ_pos) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 fun α => scaled_pairing_coeff_square_bound ▸ sz α
  have H0 : 0 ≤ H := by linarith
  have padic_field_derivation : 0 ≤ Δ := by linarith
  have evr_100 : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ) := by
    have : (t : ℝ) ≤ (c₁ + 1 : ℕ) * (M * Δ) ^ c₁ := t1.trans (by gcongr; exact le_mul_of_one_le_left padic_field_derivation a1)
    calc ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) := by push_cast; ring
      _ ≤ _ := by gcongr
  have blm_100 : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  replace hc := (hc _ hX).2
  beta_reduce at hc
  have AnalyticPolynomials_1 : (1 : ℝ) ≤ (c₂ + 1 : ℕ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast c₂.succ_pos) (one_le_pow₀ (blm_100.trans evr_100))
  have DedekindArithmetic_10 : (c₂ : ℝ) * (((q * (M * t) : ℕ) : ℝ) * Δ) ^ c₂ ≤ (c₂ + 1 : ℕ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ :=
    mul_le_mul (Nat.cast_le.2 c₂.le_succ) (pow_le_pow_left₀ (by linarith) evr_100 _) (by positivity) (by positivity)
  generalize ((c₂ + 1 : ℕ) : ℝ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ = Y at hc AnalyticPolynomials_1 DedekindArithmetic_10
  obtain ⟨g', t', u0, u1, h_integrable_59, sz'⟩ := h1 c₀ (Y * H) hM (one_le_mul_of_one_le_of_one_le AnalyticPolynomials_1 H1) hF hG
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((combine_algebra_blocks s N K F).2.2.2.2.2.1 L _).1, (combine_algebra_blocks s N L _).2.1] at this
      exact PolynomialHeightBounds.mono this (mul_le_mul_of_nonneg_right DedekindArithmetic_10 H0)⟩
  have h_le_4436 : 1 ≤ M * Δ * Y := one_le_mul_of_one_le_of_one_le hX AnalyticPolynomials_1
  have singleton_height_bound_iff : (cf c₀ : ℝ) * (M * Δ * (Y * H)) ^ cf c₀ ≤ cm * (M * Δ * Y) ^ cm * H ^ cf c₀ := by
    rw [← mul_assoc, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (hm _ analytic_at_of_local_condition)) (pow_le_pow_right₀ h_le_4436 (hm _ analytic_at_of_local_condition)) (by positivity) (by positivity)) (by positivity)
  have ScaledDerivationConditions : (0 : ℝ) ≤ cm * (M * Δ * Y) ^ cm := by positivity
  generalize (cm : ℝ) * (M * Δ * Y) ^ cm = Z at hc singleton_height_bound_iff ScaledDerivationConditions
  have mem_subfield_of_algebraic_sequence : 1 ≤ H ^ cf c₀ := one_le_pow₀ H1
  have le : (m : ℝ) ≤ Z * H ^ cf c₀ := (Nat.le_floor_iff (by positivity)).1 (not_lt.1 (exi_136 _ ⟨g', t', u0,
    u1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c₁.le_succ) (by positivity)), h_integrable_59, fun α =>
      PolynomialHeightBounds.mono (sz' α) (singleton_height_bound_iff.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ (Z + (1 : ℕ)) ^ 2 := by
    rw [pow_succ, mul_comm 2, pow_mul, Nat.cast_succ] at scaled_pairing_coeff_square_bound
    rw [Nat.cast_succ, Nat.cast_one]
    generalize H ^ cf c₀ = u at scaled_pairing_coeff_square_bound mem_subfield_of_algebraic_sequence le
    have e1 : u * H ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
    have e2 : u ≤ Z + 1 := (le_mul_of_one_le_right (by linarith) H1).trans e1
    have := mul_le_mul e2 e1 (by positivity) (by linarith)
    nlinarith
  obtain ⟨w, wei_121, -, hT⟩ := (abv_100 K (matrix_action_on_polynomial g.val F) _ hF'.multiadditive_extension (le_trans (by exact_mod_cast m.succ_pos) fin)).2 hF.pos fun α => PolynomialHeightBounds.mono (sz α) fin
  have tez_100 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 wei_121.ne'
  rw [← ((combine_algebra_blocks s N K _).2.2.2.1 d hF.multiadditive_extension).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ tez_100, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ tez_100, one_smul, Units.inv_mul]⟩, fun α => NumberFieldValuation.mono (hT α) hc⟩

end ProjectiveVarieties_1
