module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.IndependentPairApproximation_M55734
public import P.MeasureFinsetUnionLeSum_M49769

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ProductMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {D : Type} [Fintype D] [DecidableEq D]

def modular_pair_equiv (q s : ℕ) : mem_of_coordinate_extension D q × mem_of_coordinate_extension D s ≃ mem_of_coordinate_extension D q × mem_of_coordinate_extension D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem uniformization_coordinate_bound {q s : ℕ} [NeZero q] [NeZero s] {X : characteristic_locus → mem_of_coordinate_extension D q} {Y : characteristic_locus → mem_of_coordinate_extension D s}
    (h : siegel_uniformization_1 (exi_114 X Y)) : siegel_uniformization_1 (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := siegel_uniformization_comp_equiv h (modular_pair_equiv q s)
  exact siegel_uniformization_fst_of_prod_1 (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem integer_lift_apply {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : mem_of_coordinate_extension D s) (j : D) :
    bs.repr (com_125.Field.exists_uniform_adjoint_residual_bound bs x) j = ((x j).val : ℤ) := by
  unfold com_125.Field.exists_uniform_adjoint_residual_bound
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem translate_coordinates_neg {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : mem_of_coordinate_extension D q) (d : mem_of_coordinate_extension D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = translate_coordinates bs x (-(com_125.Field.exists_uniform_adjoint_residual_bound bs d)) := by
  funext j
  simp [translate_coordinates, basis_coordinates_mod, integer_lift_apply, sub_eq_add_neg]

theorem log_parameter_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L) {m r q : ℕ}
    (hS : E.RelativeDifferentialPointData m r q) (hc : 1 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, h_mem_1684⟩, h_loc_16275⟩, -⟩ := E.log_terms_le_fractional_powers
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := h_loc_16275
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ pol_110 (by omega)) h_loc_22088
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_mem_2083 (by omega)) h_le_6179
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simpa [BlowupSequenceOpenCover.Υ, BlowupSequenceOpenCover.P] using this
  have h_loc_7122 : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.five_le_of_matrix_bound
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have ten_101 := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [BlowupSequenceOpenCover.P] using ten_101)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have h_le_7967 : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have h_le_4907 : 0 ≤ E.sc.τ := E.sc.tau_pos.le
  have h_le_2358 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have val_151 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul h_mem_1684 h_le_2358 (by positivity) h_le_4907
  have valuation_condition_of_analytic_hypotheses : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have prime_measure_eq_4 : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have h_le_8537 : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have abv_100 : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ProductMeasure

end
