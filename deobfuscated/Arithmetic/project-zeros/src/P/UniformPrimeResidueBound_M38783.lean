module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.SignOrderOfBounds_M93675
public import P.NonnegativeFamilyBoundSmul_M27330
public import P.PositiveScaleResidueEstimate_M58656
public import P.EvenThetaPrimeMeasureEstimate_M14095

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory


variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

open Classical in
theorem uniform_prime_residue_bound (S : DerivationEmbeddingInvariance D) (hW : com_125.pri_102) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, com_125.nonnegative_function_family_bound n (b β)) (hc : ∀ β, com_125.nonnegative_function_family_bound n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
        (OnePoint.some (s : ZMod p)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : projective_residue_lift (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : projective_residue_lift (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : projective_residue_lift (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, sign_order_of_bounds r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have h_le_1210 : ∀ β i j μ, sign_order_of_profiles r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : isi_100 (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, isi_100 (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    PrimeModularArithmetic.even_theta_uniform_estimate S hW hn hp hrp int_109 ha b c hb hc hb01 hbs hcb (fun β => sign_order_of_bounds r (b β) (c β))
      (fun β => sign_order_of_profiles r a (b β) (c β)) hK h_le_1210 projective_residue_lift h1 h2 h3 s
  have hP : ∀ β, isi_100 (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ matrix_family_bilinear_form (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    PrimeModularArithmetic.positive_scale_residue_estimate S hW hn hp hrp int_109 ha b c hb hc hb01 hbs hcb (fun β => sign_order_of_bounds r (b β) (c β))
      (fun β => sign_order_of_profiles r a (b β) (c β)) hK h_le_1210 projective_residue_lift h1 h2 h3 s β
  have hB : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, isi_100 (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    PrimeModularArithmetic.even_theta_prime_measure_estimate S hW hn hp hrp int_109 ha b c hb hc hb01 hbs hcb (fun β => sign_order_of_bounds r (b β) (c β))
      (fun β => sign_order_of_profiles r a (b β) (c β)) hK h_le_1210 s
  have hI : ∑ β, matrix_family_bilinear_form (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ≤ matrix_family_bilinear_form (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) :=
    Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le _ Finset.univ _
  have hS : ∑ β, isi_100 (theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ matrix_family_bilinear_form (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_symm_integral]
    linarith
  have h0 : dist (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v))
      (OnePoint.some (s : ZMod p))) (prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • sign_order_of_bounds r (b β) (c β)) (fun ω => Z ω β) (projective_residue_lift v)) (OnePoint.some (s : ZMod p))) (y := prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n ((3 * a) • sign_order_of_profiles r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
