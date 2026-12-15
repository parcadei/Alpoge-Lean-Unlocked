import P.SmoothHomogeneousFamily_M18426
import P.ResidueBound_M62700
import P.AuxiliaryArithmeticConditionHolds_M86999

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private lemma pow_le_exp_of_log_le {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def modular_matrix_condition_15 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (z : σ → ℝ) (π : ℝ),
    modular_profile_condition Z z π → SmoothHomogeneousFamily S Z (π + ∑ α, 2 * Real.exp (n * S.log_scale - z α)) 0

theorem modular_matrix_exponential_bound : modular_matrix_condition_15 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_5310, h_loc_15135, -⟩ := auxiliary_arithmetic_condition_holds
  intro A d n S σ _ _ Z z π int_109
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := h_loc_15135 _ Z _ int_109.1 (h_loc_5310 Z z π int_109 _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact pow_le_exp_of_log_le P.2.pos n (S.member_conditions_eq P hP).2

def modular_matrix_condition_8 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → residue_measure) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    SmoothHomogeneousFamily S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        SmoothHomogeneousFamily S (residue_pair_transform Z α γ β χ) p (m + 2 * T)

theorem residue_matrix_exp_bound : modular_matrix_condition_8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_3926, -⟩ := auxiliary_arithmetic_condition_holds
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, hAnd, -, -, -, -, h_arg_3739, -⟩ := residue_bound_1
  intro A d n S σ _ _ Z p m α γ β χ T int_109 hαγ hβ hT
  refine h_loc_13884 S _ _ _ _ (hAnd S _ _ _ _ int_109 (h_arg_3739 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_arg_3926 _ Z E p α γ β χ hE hαγ hu⟩

def matrix_residue_bound : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → residue_measure) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    SmoothHomogeneousFamily S Z p m →
        S.prime_interval_estimate m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    SmoothHomogeneousFamily S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem residue_matrix_condition_19 : matrix_residue_bound := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_18302, -⟩ := auxiliary_arithmetic_condition_holds
  obtain ⟨-, -, -, -, -, -, -, h_loc_13884, hAnd, -⟩ := residue_bound_1
  intro A d n S σ _ _ τ _ _ Z p m m' M int_109 hM
  refine h_loc_13884 S _ _ _ _ (hAnd S _ _ _ _ int_109 hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, h_loc_18302 _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma sum_exp_le_of_card_le {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (blo_104 : 20 ≤ J) (exh_100 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have h_loc_16021 : 0 < J := by linarith
  have h_le_8402 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have h_loc_5629 (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos h_loc_16021 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (h_le_8402.trans exh_100) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => h_loc_5629 α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one h_loc_16021).2 (by linarith))

def modular_matrix_growth_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → residue_measure) (z : σ → ℝ) (π : ℝ),
    PrimeWindowBounds S b J t → PrimeSumParameters_2 n b C S.combined_degree_bound_4 J t → modular_profile_condition Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    SmoothHomogeneousFamily S Z (π + J⁻¹) 0

theorem finite_matrix_estimate_2 : modular_matrix_growth_condition := by
  intro A d n S σ _ _ b C J t Z z π hS contains_special_linear_2 int_109 hz hcard
  have hsum := sum_exp_le_of_card_le contains_special_linear_2.twenty_le_index contains_special_linear_2.derivation_bound_of_gauss_valuation contains_special_linear_2.parameter_bounds_1.2.1 hz hcard
  rw [← hS.log_scale] at hsum
  obtain ⟨B, hB, hE⟩ := modular_matrix_exponential_bound S Z z π int_109
  refine ⟨B, hB, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP h_loc_24806
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end ExplicitBounds_1.meromorphic_valuation_condition_2
