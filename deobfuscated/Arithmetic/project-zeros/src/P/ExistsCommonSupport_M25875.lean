module

public import P.SmallRangeSequence_M22798
public import P.GeneratedAlgebraFamilyComparison_M71056
public import P.BilinearFormLowerBound_M42036
public import P.NormFinsetSumLe_M33164
public import P.GaloisFamilyEstimate_M56282
public import P.ResidueValueNeBase_M40698
public import P.PrimeFamilyGaloisEstimate_M78063
public import P.NonnegativeFamilyBoundZero_M48772
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem uniform_coordinate_pair_1 {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : characteristic_locus → mem_of_coordinate_extension w.D q') (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q) (hU : siegel_uniformization_1 (exi_114 X fun o k => h_loc_24608 k o)) :
    siegel_uniformization_1 (exi_114 X fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := uniform_pair_iff.1 hU
  have hs := Indep.finite_polynomial_system_estimate hY hXY.symm fun x : mem_of_coordinate_extension w.D q' =>
    Equiv.addRight (fun _ : κ => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (-exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x))
  exact uniform_pair_iff.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem exists_common_support {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → galois_weight_type L)
    (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (hS : ∀ k, SublatticeShiftAndTailConditions w sc c B m (S k)) (hsum : SublatticeShiftAndTailConditions w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → galois_weight_pairing_2 m (S k) (S l) = 0) (hei_103 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q')
    (hlo_172 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : characteristic_locus → mem_of_coordinate_extension w.D q') (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q)
    (hU : siegel_uniformization_1 (exi_114 X fun o k => h_loc_24608 k o)) :
    siegel_uniformization_1 (exi_114 X fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) ∧
      dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂
          witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o))
        (R.pow_100 (∑ k, S k) q' X ⊞₂ witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k))
               (witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := uniform_coordinate_pair_1 X h_loc_24608 hU
  obtain ⟨hX, h_loc_3096, -⟩ := uniform_pair_iff.1 hU
  have h_loc_9900 : ∀ k, siegel_uniformization_1 (h_loc_24608 k) := ((joint_iff_marginals_and_independence (E := h_loc_24608)).1 h_loc_3096).1
  have h_loc_7431 : Loc (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) := (uniform_pair_iff.1 hAU).2.1.1
  have h_le_1240 := (uniform_pair_iff.1 hAU).2.1
  obtain ⟨hm1, hmn, g, h_loc_2028, h_le_7586, -⟩ := id hsum
  have hn : (RationalUltrascale.depth sc m).n = m := RationalUltrascale.depth_index hm1 hmn
  obtain ⟨-, hT', lie_bracket_eq_zero_of_ne, -⟩ := RationalUltrascale.depth_scale_parameters sc m
  have hT := sc.hundred_le_thirtieth_power
  have he0 := sc.ramification_index_pos
  have h_le_4907 := sc.tau_pos
  have h_loc_6344 : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc := w.card_domain_le_bound
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have h_loc_6340 : w.extension_set_of_finset ≤ (RationalUltrascale.depth sc m).T :=
    (le_self_pow₀ h_ne_85 (by norm_num : (10 : ℕ) ≠ 0)).trans h_loc_2028.2.2.2
  have combine_arithmetic_bounds : w.GeneratedFunctionAlgebra (RationalUltrascale.depth sc m).ω := h_loc_2028.2.2.1.generated_algebra_of_ideal_bounds
  have h_le_4833 : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_7096 : H (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) ≤ sc.T ^ 2 := by
    refine (com_125.entropy_le_log_card_of_loc h_loc_7431).trans ?_
    have exh_100 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have h_loc_11165 : Real.log (Fintype.card (κ → mem_of_coordinate_extension w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [h_loc_11165]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul h_le_4833 hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, nonnegative_function_family_bound m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, h_mem_1067⟩ := hS k
    exact ⟨(h_mem_1067 τ).1, (h_mem_1067 τ).2.2⟩
  have h_loc_13532 : ∀ i : κ × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have h_ne_zero_1021 : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => hei_103 i.1 i.2
  have adj_101 : SublatticeShiftAndTailConditions w sc c B m (0 : galois_weight_type L) :=
    ⟨hm1, hmn, g, h_loc_2028, h_le_7586, fun τ => ⟨com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11.PlaceMeasure_6.nonnegative_family_bound_zero_1 m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, h_le_6179, -⟩ := h_loc_2028.1
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_loc_22088
  have h_ne_zero_1056 : 0 < g.β := by linarith
  have h_loc_15369 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_1684 h_ne_zero_1056.le
    rwa [inv_mul_cancel₀ h_ne_zero_1056.ne'] at this
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have h_le_5813 : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ h_loc_8098 hc
    rw [pow_one] at this
    exact this.trans h_le_6179
  have h_loc_9380 : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have hlo_156 := h_loc_2028.2.2.2
    rcases le_or_gt w.extension_set_of_finset 10 with h | h
    · nlinarith
    · have h2 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_le_2758 : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left h_le_5813 h_le_4907.le, mul_le_mul_of_nonneg_right h_loc_15369 (by linarith : (0 : ℝ) ≤ sc.T)]
  have h_le_1780 : 1 ≤ sc.lo := by linarith
  have hlo_101 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ q' := by
    intro P hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) h_loc_19448
    have h_le_4947 : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have h_loc_542 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 m
    have h_ne_zero_1227 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 h_le_4907.le, mul_le_mul_of_nonneg_left h_le_2758 h_le_4947,
        mul_le_mul_of_nonneg_left h_loc_9380 h_le_4947]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left h_le_1780 h_le_4947, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ h_ne_zero_1227]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_542 (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast h_loc_542.trans h2
  have h_loc_18293 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ tan_101]; linarith
  have hx := R.parameter_estimate m S (fun _ => q) h_loc_24608 (fun _ => (1 : ℝ≥0)) h_le_4833 hS (fun _ => hq) h_loc_9900 (fun _ => le_rfl)
  have hx' := R.parameter_estimate (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.parameter_estimate (ν := Unit) m (fun _ => (0 : galois_weight_type L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => adj_101) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have h_subset_15 : ∀ y : w.W.M.F, (prime_power_fiber_scaling_finset_sum (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [prime_power_fiber_scaling_finset_sum]
  simp only [one_smul] at hx hx' hx0
  rw [h_subset_15] at hx' hx0
  rw [R.zero] at hx0
  have h_loc_18213 : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n))
      (ε : ℝ) (V : Unit → characteristic_locus → 𝓞 L), w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n ε E' V → siegel_uniformization_1 (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n)),
      siegel_uniformization_1 (fun o i => E' i o) → ∀ i, w.exists_derivation_over_algebraic_extension.con_100 P (RationalUltrascale.depth sc m).n 0 (E' i) = 0 := fun P E' hle_121 i =>
    com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11.PlaceMeasure_6.cone_zero_of_uniformization w.exists_derivation_over_algebraic_extension P _ (((joint_iff_marginals_and_independence (E := E')).1 hle_121).1 i)
  have h_mem_1930 : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (RationalUltrascale.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n)),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ E' (fun _ => w.conjugate_integer_family 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) ∧
      siegel_uniformization_1 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.pow_100 P (RationalUltrascale.depth sc m).n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_loc_24608 i.1) (fun o' => -w.conjugate_integer_family 1 X o') o))) ∧
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.pow_100 P (RationalUltrascale.depth sc m).n
          (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_loc_24608 i.1) (fun o' => -w.conjugate_integer_family 1 X o') o)))
        (fun k => w.conjugate_integer_family 1 (h_loc_24608 k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
    obtain ⟨he1, h_loc_3991⟩ := hlo_101 P hP
    obtain ⟨E', h_loc_1873, h_loc_13117, blo_104, h_loc_13119⟩ :=
      EquivariantFieldMeasure.residue_value_ne_base w hSp (n := (RationalUltrascale.depth sc m).n) (Or.inr h1) h_loc_3991 X h_loc_24608 hU
    exact ⟨E', ⟨h_loc_1873.1, fun α τ' => (h_loc_1873.2 α τ').trans (by linarith)⟩, h_loc_13117, blo_104,
      ⟨h_loc_13119.1, fun α τ' => (h_loc_13119.2 α τ').trans (by linarith)⟩⟩
  have hN : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (com_125.Field.Quantitative_1.GaloisSubgroups_1.norm_finset_sum_le_1 w _ _).trans ?_
    have h1 : ∀ k, isi_100 (R.pow_100 (S k) q (h_loc_24608 k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.power_basis_different_norm_bound hc nor_101 (hS k) hq (h_loc_9900 k)
      have h3 : 0 ≤ isi_100 (R.pow_100 (S k) q (h_loc_24608 k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, isi_100 (R.pow_100 (S k) q (h_loc_24608 k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have lie_103 : isi_100 (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [isi_100, dist_self]; positivity
  have h_le_1841 : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have h_le_4101 : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) h_loc_6344]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [prime_power_fiber_scaling_finset_sum, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o))
            (R.pow_100 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine generated_algebra_family_comparison h_loc_6340 combine_arithmetic_bounds hx hx' h_loc_7431 h_loc_7431 h_loc_7096 h_loc_7096 le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
            haveI : NeZero ((P : ℕ) ^ (RationalUltrascale.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', h_loc_1873, h_loc_13117, blo_104, h_loc_13119⟩ := h_mem_1930 h1 P hP
            refine ⟨_, E', h_loc_13119, h_loc_1873, ?_⟩
            have hc' := GlobalVolumeBounds.galois_family_estimate w   hSp (fun i => S i.1 i.2) h_loc_13532 hle h_ne_zero_1021 (fun k l _ exists_compatible_local_transform => absurd (Fintype.card_le_one_iff.1 h1 k l) exists_compatible_local_transform) h_le_1240 E' (h_loc_18213 P E' _ _ h_loc_1873)
              h_loc_13117 (fun i a => w.pow_100 P (RationalUltrascale.depth sc m).n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (a i.1))) blo_104
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_loc_6344]
    · have key : dist ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o))
            (R.pow_100 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine generated_algebra_family_comparison h_loc_6340 combine_arithmetic_bounds hx hx' h_loc_7431 h_loc_7431 h_loc_7096 h_loc_7096 le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, hle_121, hd, -⟩ :=
            ArithmeticFamilyMeasure.prime_family_galois_estimate S hc hS hsum hdisj hei_103 hcard h2 hq hq' hlo_172 X h_loc_24608 hU P hP
          refine ⟨E, E', hE, hle_121, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_loc_6344]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [prime_power_fiber_scaling_finset_sum]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ∧
            matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine galois_profile_comparison h_loc_6340 combine_arithmetic_bounds hx hx0 h_loc_7431 h_loc_7431 h_loc_7096 h_loc_7096 zero_le_one le_rfl hN lie_103 ?_
            intro P hP
            have hSp : P ∈ w.GermExpressionBound := combine_arithmetic_bounds hP
            haveI : NeZero ((P : ℕ) ^ (RationalUltrascale.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', h_loc_1873, h_loc_13117, blo_104, h_loc_13119⟩ := h_mem_1930 h1 P hP
            refine ⟨_, E', h_loc_13119, h_loc_1873, ?_⟩
            have hc' := GlobalVolumeBounds.galois_weight_family_estimate     w hSp (fun i => S i.1 i.2) h_loc_13532 hle h_ne_zero_1021 (fun k l _ exists_compatible_local_transform => absurd (Fintype.card_le_one_iff.1 h1 k l) exists_compatible_local_transform) h_le_1240 E'
              (h_loc_18213 P E' _ _ h_loc_1873) h_loc_13117 (fun i a => w.pow_100 P (RationalUltrascale.depth sc m).n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (a i.1))) blo_104
            simp only [Pi.zero_apply, hz P E' (h_loc_18213 P E' _ _ h_loc_1873), com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11.PlaceMeasure_6.finset_sum_character_zero_1,
              MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1, one_smul]
            erw [MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_le_1841]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ∧
            matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.pow_100 (S k) q (h_loc_24608 k)) ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.W (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine galois_profile_comparison h_loc_6340 combine_arithmetic_bounds hx hx0 h_loc_7431 h_loc_7431 h_loc_7096 h_loc_7096 zero_le_one le_rfl hN lie_103 ?_
          intro P hP
          obtain ⟨E, E', hE, hle_121, -, hip⟩ :=
            ArithmeticFamilyMeasure.prime_family_galois_estimate S hc hS hsum hdisj hei_103 hcard h2 hq hq' hlo_172 X h_loc_24608 hU P hP
          refine ⟨E, E', hE, hle_121, ?_⟩
          simp only [Pi.zero_apply, hz P E' (h_loc_18213 P E' _ _ hle_121), com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11.PlaceMeasure_6.finset_sum_character_zero_1,
            MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1, one_smul]
          erw [MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1]
          exact abs_le.1 hip
      simp only [MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top, MetricCone.zero_box_add_1, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_le_1841]
        _ = _ := by ring

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
