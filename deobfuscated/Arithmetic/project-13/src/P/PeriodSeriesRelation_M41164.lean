import P.ModelLiftingPrinciples_M89658
import P.EnergyGapLePerturbedNormSq_M96186
import P.PairingSingletonEqIntegral_M11882
import P.PrimeIdealExtensionStep_M55885
import P.PrimePowPos_M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open w_arith.AllDegreesForm_1.NumberFieldPrimeSets.local_factor_prime_norm_bound NumberField translated_modular_norm

namespace local_factor_prime_condition
section Pair
variable {A : MaskedCoefficientBounds} {P : A.IntegralFieldRealization} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : witt_vector_ring P.1}
  {u y z : Fin (K + 2) → (A.exists_residue_specialization P).M.F}
  {x z' : (A.exists_residue_specialization P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (equivariant_prime_family_bound v • y v) ≤ 2)
  (hx : dist x (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) ≤ 1)
include hd hu hx

theorem dist_weighted_sum_le_of_interpolation {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => equivariant_prime_family_bound v • z v) (witt_to_projective_point t))
      ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 (N := fun v => residue_point_over_closure (N v : ZMod P.1))
      (PrimeResidues_4.injective_of_injective_mod.comp inj) u
    (fun v => equivariant_prime_family_bound v • z v) (witt_to_projective_point t)).1
  have sum : ∑ v, dist (u v) (equivariant_prime_family_bound v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have exi_200 := dist_triangle (u v) (equivariant_prime_family_bound v • y v) (equivariant_prime_family_bound v • z v)
      rw [MetricCone.dist_smul_smul] at exi_200
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (equivariant_prime_family_bound v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (exists_eval_growth_lipschitz.trans sum)) exact).trans_eq
      (by ring))

theorem sum_distance_defect_estimate (mat_110 : dist_half_smul_le_of_dist_le) {r ρ μ : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, isi_100 (y v) = ρ)
    (hz : ∀ v, isi_100 (z v) = r) (hr : isi_100 z' = r) (mean : z'.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (has_100 : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ isi_100 x.exists_maximal_ideal_of_valuation * r := by
  have hm : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have filtration_pair_component := hadamard_cone_matrix_estimate mat_110 tendsto_inv_pow_at_top_zero he hz hy hd hu
  have mab_100 := pairing_sub_le_dist_mul_norm z' (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) x
  have cs := (abs_le.1 (abs_bilinear_form_le_1 x.exists_maximal_ideal_of_valuation z'.exists_maximal_ideal_of_valuation)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Mri_100.size_le_of_bounded_filtration hm _).trans_eq hr) (matrix_norm_nonneg x.exists_maximal_ideal_of_valuation)
  rw [Mri_100.bilinear_form_centered hm, mean, mul_zero, sub_zero, matrix_family_pairing_comm] at cs
  rw [hr, dist_comm, matrix_family_pairing_comm] at mab_100
  linarith [mul_le_mul_of_nonneg_left hx tendsto_inv_pow_at_top_zero.le]
end Pair

variable {A : MaskedCoefficientBounds}
theorem map_residue_centered (P : A.IntegralFieldRealization) (y : A.M.F) : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, MaskedCoefficientBounds.residue_map_preserves_invariants, MaskedCoefficientBounds.residue_map_commutes_with_scaling]

theorem residue_specialization_pairing_bound (P : A.IntegralFieldRealization) {y y' : A.M.F} {z z' : (A.exists_residue_specialization P).M.F} {e : ℝ}
    (h : dist (A.map_105 P y) z ≤ e)
    (h' : dist (A.map_105 P y') z' ≤ e) (mean : z.mul_volume_ball_le_lintegral_of_circle_average = 0) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation ≤
        matrix_family_bilinear_form z' z + (isi_100 y.exists_maximal_ideal_of_valuation + isi_100 z') * e := by
  have hm : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have red := MaskedCoefficientBounds.pairing_le_residue_pairing P y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation
  have a := pairing_sub_le_dist_mul_norm (A.map_105 P y.exists_maximal_ideal_of_valuation) (A.map_105 P y'.exists_maximal_ideal_of_valuation) z'.exists_maximal_ideal_of_valuation
  have b := pairing_sub_le_dist_mul_norm z'.exists_maximal_ideal_of_valuation (A.map_105 P y.exists_maximal_ideal_of_valuation) z.exists_maximal_ideal_of_valuation
  rw [MaskedCoefficientBounds.integrality_test_map_residue, matrix_family_pairing_comm _ z'.exists_maximal_ideal_of_valuation] at a
  rw [Mri_100.bilinear_form_centered hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((Mri_100.dist_normalize_le_of_zero hm _ _).trans h') (matrix_norm_nonneg y.exists_maximal_ideal_of_valuation)
  have b' := mul_le_mul (Mri_100.size_le_of_bounded_filtration hm z') ((Mri_100.dist_normalize_le_of_zero hm _ _).trans h) dist_nonneg
      (matrix_norm_nonneg z')
  rw [← map_residue_centered] at a' b'
  linarith

theorem exists_irreducible_decomposition {y : A.M.F} {ρ : ℕ} (fin : A.type_a_weight_parity_condition y) (scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.ProbabilityAction ρ (equivariant_prime_family_bound v * A.D y) y' ∧ dist y' (equivariant_prime_family_bound v • y) ≤ 2 := by
  unfold equivariant_prime_family_bound
  split_ifs
  · exact ⟨y, ⟨fin, scaled_pair_sum, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, mab_100⟩ := A.exists_scaled_filtration_approximation_1 fin scaled_pair_sum.exists_computable_growth_exponent 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, mab_100⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_power_between_bounds {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem eventually_injective_mod_prime {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem ne_integer_multiple_of_house_bound {s : A.Pol_101} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.Pol_101) * (Q : A.Pol_101) : A.Pol_101) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end local_factor_prime_condition

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

variable {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n)

private theorem scale_parameter_nonneg_1 (hU : L.ScaleSeparationBounds) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem scale_parameter_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.J := by
  have hx := scale_parameter_nonneg_1 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem three_mul_scale_le (hU : L.ScaleSeparationBounds) : 3 * L.x ≤ L.J := by
  have hx := scale_parameter_nonneg_1 L hU
  have hH := hU.size.2.2.1
  have h_loc_18083 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.hundred_le_u_of_scale_separation.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem scale_kappa_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold ArithmeticScaleData.κ₁
  linarith

private theorem weighted_log_sum_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.local_log_height := by
  have := scale_parameter_nonneg L hU
  unfold ArithmeticScaleData.local_log_height
  positivity

private theorem lift_mono_bounds (hB : prime_degree_condition_3) (hU : L.ScaleSeparationBounds) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := scale_parameter_nonneg L hU
    unfold ArithmeticScaleData.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem constant_projective_direction (P : A.IntegralFieldRealization) : projective_direction_relation P fun _ _ : Unit => (1 : A.Pol_101) := by
  unfold projective_direction_relation IntegralDifferentialBasis
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem quadratic_factor_le (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem add_powers_le_large_power (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem period_series_relation (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem lift_of_base_reduction (hB : prime_degree_condition_3) (hD : prime_arithmetic_hypothesis) (hU : L.ScaleSeparationBounds) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ ArithmeticScaleData.complex_matrix_reduction_consequences L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := scale_parameter_nonneg_1 L hU
  have hκ := scale_kappa_nonneg L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_loc_17243
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ ArithmeticScaleData.complex_matrix_reduction_consequences L.x 0 z := by simp [ArithmeticScaleData.complex_matrix_reduction_consequences]
    have hb := (hB L hU).1 z (by linarith) (h_loc_17243 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact lift_mono_bounds L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_loc_17243
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have h_loc_12155 := three_mul_scale_le L hU
    have ten_101 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) ten_101
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((ArithmeticScaleData.encard_ge_of_short_vector z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have exh_100 : Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (ArithmeticScaleData.encard_ge_of_short_vector z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hle_124 : 0 ≤ Real.log (ArithmeticScaleData.encard_ge_of_short_vector z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_loc_17243 z' (by simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)) (fun _ _ : Unit => (1 : A.Pol_101))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (ArithmeticScaleData.encard_ge_of_short_vector z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_loc_17243 z' (by simp only [ArithmeticScaleData.complex_matrix_reduction_consequences, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have exists_square_parameter_configuration := quadratic_factor_le 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (add_powers_le_large_power p j)
    have hUc := le_trans (period_series_relation (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans exists_square_parameter_configuration hUc) ih₁ ih₂
    exact lift_mono_bounds L hB hU le_rfl exists_square_parameter_configuration hd

private theorem nonmembership_relation : relation_of_nonmembership (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [relation_of_nonmembership]

private theorem relation_of_index_lt (k : ℕ) (hk : k < n) :
    relation_of_nonmembership (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [relation_of_nonmembership, Pi.single_apply, Fin.ext_iff]

theorem nonnegative_finite_bound : auxiliary_core_condition_1 := by
  intro hB hD A n L hU p z hN hp hz hzJ h_loc_17243 j hj
  have hx := scale_parameter_nonneg_1 L hU
  have blo_104 := scale_parameter_nonneg L hU
  have h_loc_8439 : 0 ≤ z := le_trans (by positivity) hz
  have h_le_3117 := weighted_log_sum_nonneg L hU
  unfold ArithmeticScaleData.weighted_order_bound
  rcases Nat.eq_zero_or_pos j with rfl | h_lt_753
  · rw [nonmembership_relation]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.Pol_101))).1
      fun P => constant_projective_direction P
    refine lift_mono_bounds L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.local_log_height := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [relation_of_index_lt k hk]
    have h := lift_of_base_reduction L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_loc_17243
    refine lift_mono_bounds L hB hU ?_ (period_series_relation p ⟨k, hk⟩) h
    have analytic_bound_of_normalizer_reduction : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h_le_1542 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h_le_1542
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul analytic_bound_of_normalizer_reduction hzJ h_loc_8439 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC blo_104
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have commutator_of_weight_vector := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold ArithmeticScaleData.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.local_log_height =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold ArithmeticScaleData.local_log_height
      ring
    rw [e1, e2]
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace prime_index_condition

variable {A : MaskedCoefficientBounds} {n : ℕ}

theorem residue_mem_integral_filtration (U : A.M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by norm_num),
    Mri_100.step_eq_bot_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h₀, h₁]

theorem degree_nat_smul (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.density_shift_smul (N : ℝ≥0) 0 y
  rw [Mri_100.scalar_action_zero] at e
  rw [e, NNReal.coe_natCast]

theorem norm_action_invariant (g : configuration_permutation_subgroup) (y : A.M.F) : isi_100 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  have e : (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation := by
    rw [Mri_100.exists_maximal_ideal_of_valuation, A.toNormalizedMeasureAction.projection_coloring_invariant]; rfl
  rw [e, MetricCone.isi_100, MetricCone.isi_100, ← (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq y.exists_maximal_ideal_of_valuation 0,
    A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement]

end prime_index_condition

namespace BlockMatrixModel.ScaleSeparationBounds_1
variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1)
include h

private theorem integral_bound_le_threshold : K.S.scaled_observable_preserves_invariant_tensors ≤ K.D₀ :=
  h.scaled_observable_preserves_invariant_tensors.trans ((div_le_self h.scale_j_pos.le (h.one_le_relation_prime_pow 60)).trans h.low.2.2.1)

private theorem subspace_condition_of_small_complexity {c : ℕ} {y : A.M.F} (hy : K.sequence_level_condition c y) (hc : c ≤ K.Q ^ 200) :
    K.S.wit_100 y := by
  obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  refine ⟨exists_map_of_commuting_action, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.base_constant_pos.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_pos 200).le h_loc_7310) h.base_constant_pos.le
    _ ≤ K.S.auxiliary_matrix_minor := h.low.2.1

private theorem projector_mem_poly_subspace {y : A.M.F} (hy : K.AdjointInvariantProjector y) : K.S.wit_100 y := by
  obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
  have family_projection_1 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hundred_le_Q; omega) (by norm_num)
  refine ⟨exists_map_of_commuting_action, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.base_pow_mono (by norm_num)) family_projection_1)
          h.base_constant_pos.le
    _ ≤ K.S.auxiliary_matrix_minor := h.low.2.1

private theorem projector_criteria_of_height_transfer (transfer : HeightTransfer_1) : SmallHeightProjectorCriteria K := by
  have padic_field_derivation := h.base_constant_pos
  have family_projection_1 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_loc_7310 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le_power_representation
  have scaled_observable_preserves_invariant_tensors := h.integral_bound_le_threshold
  refine ⟨fun c y hy hc => h.subspace_condition_of_small_complexity hy hc, ?mid, fun y hy => h.projector_mem_poly_subspace hy, ?mono, ?mv, ?box,
    ?smul, ?dist_segment_le_max, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨exists_map_of_commuting_action, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' padic_field_derivation.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_pos 10).le h_loc_7310) padic_field_derivation.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) padic_field_derivation.le)⟩
  case mv =>
    intro g y exists_map_of_commuting_action
    have hD : A.D (g • y) = A.D y := A.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    refine ⟨hD, prime_index_condition.norm_action_invariant g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
    · obtain ⟨-, hI, hlo_117⟩ := hy
      exact ⟨exists_map_of_commuting_action.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hI g, hD ▸ hlo_117⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hundred_le_Q; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.subspace_condition_of_small_complexity hy hc) (h.subspace_condition_of_small_complexity hy' hc')).1
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    obtain ⟨h_loc_5030, hI', hD'⟩ := hy'
    refine ⟨exists_map_of_commuting_action.box h_loc_5030, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    refine ⟨exists_map_of_commuting_action.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [prime_index_condition.degree_nat_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case dist_segment_le_max =>
    intro y hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    refine ⟨exists_map_of_commuting_action.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, prime_index_condition.degree_nat_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨exists_map_of_commuting_action, hI, hD⟩ := hy
    exact ⟨exists_map_of_commuting_action.2 l, (K.S.exists_bihomogeneous_coordinates.box.step y _ l exists_map_of_commuting_action hI).trans hD⟩
  case ind =>
    intro N T x hT exists_weighted_homogeneous_monic_relation hN hx
    have h_le_2899 := h.subspace_condition_of_small_complexity hx (h.one_le_q_pow 200)
    obtain ⟨fx, h_loc_23475, hne_103⟩ := hx
    have transform_polynomial_pair : A.type_a_weight_parity_condition ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := (MaskedCoefficientBounds.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hT).smul _
    have h_loc_15040 : weighted_atlas_transform.is_bounded_integral_filtration ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T : A.M.F) (N * 1) :=
      (prime_index_condition.residue_mem_integral_filtration T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_loc_2431 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.prime_pow_pos 9).le padic_field_derivation.le
    have h_loc_14607 : A.D ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [prime_index_condition.degree_nat_smul, A.residual_rank_eq_neg]
      calc (N : ℝ) * -A.finrank_adjoin_le_card_of_galois_labels T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_loc_2431
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_le_6935 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.base_pow_mono (by norm_num)) family_projection_1) padic_field_derivation.le
    have h_le_5239 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.mul_pow_le_geometric_moment (i := 0) (j := 10) (by norm_num))
    have h_le_6633 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_loc_8730 : K.AdjointInvariantProjector ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) :=
      ⟨transform_polynomial_pair, h_loc_15040.mono (by rw [mul_one]; exact hN.trans h_le_6633), h_loc_14607.trans h_le_6935⟩
    refine ⟨h_loc_8730, ?_⟩
    have hB := (transfer K.S x _ h_le_2899 (h.projector_mem_poly_subspace h_loc_8730)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_5239
    refine ⟨fx.box transform_polynomial_pair, (h_loc_23475.box h_loc_15040).mono (by omega), ?_⟩
    have scaled_corrections_mem_valuation_subring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left padic_field_derivation.le (one_le_mul_of_one_le_of_one_le (h.one_le_relation_prime_pow 9) h_loc_7310)
    have h_loc_20740 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.mul_pow_le_of_mul_le (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e family_projection_1) padic_field_derivation.le
    rw [Nat.cast_one, one_mul] at hne_103
    linarith
  case zero =>
    refine ⟨MaskedCoefficientBounds.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, by rw [zero_mul]; exact weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion, ?_⟩
    rw [A.degree_zero_1, Nat.cast_zero, zero_mul]

end BlockMatrixModel.ScaleSeparationBounds_1

theorem core_assumption_holds : core_assumption_1 := fun transfer _ _ _ h => h.projector_criteria_of_height_transfer transfer

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
