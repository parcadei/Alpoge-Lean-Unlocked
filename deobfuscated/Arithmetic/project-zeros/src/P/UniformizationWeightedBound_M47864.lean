module

public import P.SmallRangeSequence_M22798
public import P.FinsetSumMemCone_M52545
public import P.InvariantPairPrimeApproximation_M63448
public import P.BoundedProfileEstimate_M53961
public import P.DistSumLeSumDist_M63940
public import P.BinEntropyLeThreeMulSqrt_M59044
public import P.UniformizationCoord_M01095

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_div_modulus_le (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : galois_weight_type L}
    (ha : SublatticeShiftAndTailConditions w sc c B m a) (hQ : SmallRangeSequence w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW
  have hT := sc.hundred_le_thirtieth_power
  have hτ := sc.tau_pos
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := hme_102.trans h_loc_22088
  have h_lt_1188 : 0 < g.β := by linarith
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_loc_8098 (by omega)).trans h_le_6179
  have h_le_25 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left h_mem_1684 h_lt_1188.le
    rwa [mul_inv_cancel₀ h_lt_1188.ne'] at this
  obtain ⟨-, h_loc_19448⟩ := sc.exists_computable_growth_exponent P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h_loc_542 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le h_loc_19448 m
  have h_mem_1528 : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le h_loc_542
  have h_le_6392 : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have hle_130 : 0 < sc.lo := by linarith
  have h_ne_zero_368 : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos h_mem_1528 hle_130) h_le_6392
  rw [div_le_div_iff₀ h_ne_zero_368 (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right h_loc_542 (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) h_le_25) h_mem_1528.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo h_mem_1528.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left h_le_6392 hτ.le

theorem cone_degree_sqrt_bound (w : FlatUltrafilterModel L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (harnack_imaginary_part : ∀ j μ, a j μ ≤ 1) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (matrix_norm_nonneg (w.exists_derivation_over_algebraic_extension.con_100 P n a E)), ← pairing_self_eq_norm_sq, w.cone_pairing_eq P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := self_inner_le_log (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast harnack_imaginary_part j μ)
    simpa using h
  · have h0 : w.exists_derivation_over_algebraic_extension.con_100 P n a E = 0 := by
      unfold com_125.FlatUltrafilterModel.con_100
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem uniformization_weighted_bound (w : FlatUltrafilterModel L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, nonnegative_function_family_bound n (a i)) (harnack_imaginary_part : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (subspace_bound_condition.ArithmeticMeasure_13.size_sum_le_sum_size _ _).trans ?_
  calc ∑ i ∈ Finset.univ, isi_100 (w.exists_derivation_over_algebraic_extension.con_100 P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => cone_degree_sqrt_bound w P (ha i) (harnack_imaginary_part i) (uniformization_coord hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem entropy_stability_small_error (w : FlatUltrafilterModel L) (sc : RationalUltrascale) {Γ : Type} [Fintype Γ] {Z Z' : characteristic_locus → Γ} (int_109 : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : thi_100 (fun o => Z o ≠ Z' o) ≤ δ) (h_loc_18423 : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (witt_lift_matrix_condition w.W Z) (witt_lift_matrix_condition w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have hτ := sc.tau_eq_1
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_23778 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 adj_101
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt adj_101.le
  have prime_bound_le : 0 ≤ δ := (ResidueSums.frame_weight_nonneg _).trans hδ
  have h_lt_922 : sc.e ≤ 1 := he1.trans (by rw [div_le_one adj_101]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le h_lt_922
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := h_loc_18423
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ adj_101.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have h_lt_332 : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have h_loc_23783 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [h_lt_332]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h_loc_23783)
  have h_loc_6446 : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee adj_101.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le h_lt_922
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := dist_le_of_rare_disagreement_1 w.W int_109 hZ' hδ h12 hΓ
  have period_pairing_add_left_1 := GaloisEstimates.approximation_exponent_le_twice prime_bound_le (by positivity) h12 hx h_loc_6446
  calc dist (witt_lift_matrix_condition w.W Z) (witt_lift_matrix_condition w.W Z') ≤ 2 * exists_uniform_approximation_exponent δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem residue_coordinate_comparison_1 (w : FlatUltrafilterModel L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : ν → characteristic_locus → mem_of_coordinate_extension w.D q₁} {V' : ν → characteristic_locus → mem_of_coordinate_extension w.D q₂}
    (h : w.prime_power_approximation_1 P n ε E fun k => w.conjugate_integer_family 1 (V' k))
    (hδ : thi_100 (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.prime_power_approximation_1 P n (ε + δ) E fun k => w.conjugate_integer_family 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (ResidueSums.measure_le_add_of_cover (B := fun o => E (α, τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have wed_100 : w.conjugate_integer_family 1 (V α) o = w.conjugate_integer_family 1 (V' α) o := by
    show com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (V α o) = com_125.Field.exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (V' α o)
    simp only [com_125.Field.exists_uniform_adjoint_residual_bound, hC α]
  show ¬(E (α, τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 (V α) o))
  rw [wed_100, hB]
  exact fun h' => h' rfl

theorem total_degree_ge_eight {T k d c : ℝ} (hT : 100 ≤ T) (val_151 : 1 ≤ k) (h_le_8537 : k ^ 4 ≤ T) (exists_normalized_moment_derivative : 1 ≤ d) (hdc : d ≤ c)
    (extension_size_le : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have adj_101 : 0 < T := by linarith
  have hc1 : 1 ≤ c := exists_normalized_moment_derivative.trans hdc
  have hlo_110 : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans extension_size_le
  have h_loc_19758 : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans hlo_110
  have polynomial_relation_iff : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) adj_101.le (by norm_num)).1 h4

theorem dist_add_le_of_eq {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using dist_translate_scaled_sum a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := dist_translate_scaled_sum b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem bilinear_form_dist_bound {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (a y y' : X) (h : matrix_family_bilinear_form a y' = 0) :
    |matrix_family_bilinear_form a y| ≤ isi_100 a * dist y y' := by
  have := pairing_sub_profile_bound a y y'
  rwa [h, sub_zero] at this

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyBounds
