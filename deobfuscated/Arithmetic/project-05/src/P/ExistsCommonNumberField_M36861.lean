module

public import P.PowLeMajorant_M66229
public import P.SmallRangeSequence_M63347
public import P.NormalizedMomentSumBound_M22662

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
open UltrafilterScale

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {R : UltrafilterScale} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) R.n} {κ : ℝ}

theorem map_of_equiv_add_smul {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := index_tendsto_at_top.eventually h

theorem eventually_prime_scale_bounds :
    ∀ᶠ p in R.prime_scale_filter, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.eventually_prime_pair_iff]
  filter_upwards [R.eventually_mem_factorization, R.first_projection_converges.eventually (map_of_equiv_add_smul (eventually_ge_atTop 1))] with p h blo_104 _
  exact ⟨(R.mem_exp_cover_of_bounds h blo_104).2.1, (R.mem_exp_cover_of_bounds h blo_104).2.2.1⟩

theorem eventually_scale_le_prime : ∀ᶠ p in R.prime_scale_filter, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_prime_scale_bounds, R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul (eventually_ge_atTop 1))] with p h blo_104
  exact (le_self_pow₀ blo_104 (by norm_num)).trans h.1

theorem frequency_scale_bound (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.prime_scale_filter,
    IndependentSumAdditivity (ζ (R.J p.1) p.2) (exists_integral_lift_of_integer (R.J p.1) (Λ (R.J p.1))) (frequency_weight_1 (R.J p.1) (Λ (R.J p.1))) (scale_index_1 b (R.J p.1)) := by
  filter_upwards [eventually_prime_scale_bounds, R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul hT)] with p exists_group_factorization h
  obtain ⟨𝒥, hζ, -⟩ := h.exists_nonsingular_derivative_matrix
  have := normalized_moment_sum_bound (𝒥 p.2 exists_group_factorization.1 exists_group_factorization.2) (scale_index_1 b (R.J p.1)) (weight_pairing_bounds h.fil_101)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans pow_le_majorant⟩
  rwa [← (hζ p.2 exists_group_factorization.1 exists_group_factorization.2).2] at this

theorem twisted_pairing_bound (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → weight_pairing_of_twisted_conjugacy J * (R.n * exists_integral_lift_of_integer J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (scale_index_1 b J : ℝ) ^ 2 / P ≤
      ε * (scale_index_1 b J : ℝ) ^ 2 := by
  have small := (weight_pairing_tendsto_zero.mul (hκ.const_mul (R.n : ℝ))).add ((tendsto_log_pow_div_at_top 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le blo_104 P hP
  have lam := one_le_scale_index (b := b) h.fil_101
  have ht := h.fil_101
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (blo_104.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem frequency_weight_estimate (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (eva_108 : α ≠ γ)
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.prime_scale_filter,
      independent_sum_pair_condition (ζ (R.J p.1) p.2) (exists_integral_lift_of_integer (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (scale_index_1 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_uniform_prime_constant eva_108 a ha k
  filter_upwards [eventually_prime_scale_bounds, eventually_scale_le_prime, R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul (hT.and ((twisted_pairing_bound hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p exists_group_factorization hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.exists_nonsingular_derivative_matrix
  have main := hc p.2 _ _ _ (𝒥 p.2 exists_group_factorization.1 exists_group_factorization.2) (scale_index_1 b (R.J p.1)) (hζ _ _ _).1 (weight_pairing_bounds h.fil_101).1
    (weight_pairing_bounds h.fil_101).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans pow_le_majorant⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 exists_group_factorization.1 exists_group_factorization.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem residue_value_ne_base {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, siegel_uniformization_1 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.prime_scale_filter, (thi_100 fun ω => ∃ α, E p α ω ≠ (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E eventually_norm_sub_fderiv_le_second_variable hE using fun p : ℕ × Nat.Primes => residue_count_le_exp_div (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, eventually_norm_sub_fderiv_le_second_variable, ?_⟩
  have power : ∀ᶠ p in R.prime_scale_filter, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.ultrafilter_scale_value p.1) :=
    FinitePrimeMeasures.eventually_prime_scale_bound (R := { R with n := R.n + 1 })
  filter_upwards [power, eventually_prime_scale_bounds, R.tendsto_fst_ultrafilter.eventually (hz.1.and (hz.nonneg_of_invariant_approximation.and
    (map_of_equiv_add_smul (eventually_ge_atTop 2))))] with p hp exists_group_factorization ⟨low, h₀, blo_104⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans exists_group_factorization.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem little_o_scale_of_log_bound {ι : Type} {l : Filter ι} {J f : ι → ℝ} (blo_104 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (scale_index_1 b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendsto_inv_log_at_top.comp blo_104).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, blo_104.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le pow_le_majorant (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem sq_le_inv_mul_pow {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem sqrt_error_le_power {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [sq_le_inv_mul_pow ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : prime_residue_family} {y : ℕ → A.M.F} {reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem matrix_span_of_local_relations {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (theta_pair_coordinate : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (theta_pair_coordinate i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem exists_bounded_integral_filtrations (hA : d.UniformBoxBounds c) (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J)) (hz : R.max_valuation_eq_pow_mul_max_valuation z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z i) 0) (y i) (reduction_of_canonical_height_hypotheses i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matrix_span_of_local_relations (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.type_a_weight_parity_condition x.1 ∧ weighted_atlas_transform.is_bounded_integral_filtration x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .exists_bounded_local_ideal_expansion, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.hei_100 (Nat.zero_le _)⟩) (by
    filter_upwards [map_of_equiv_add_smul hT, hz.1, high, hz.nonneg_of_invariant_approximation, map_of_equiv_add_smul (eventually_ge_atTop 0),
      map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ blo_104 hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [ultrafilter_scale_value, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.fil_101])).trans low
    obtain ⟨y, reduction_of_canonical_height_hypotheses, err, hy⟩ := h.exists_bounded_filtration_of_box_bounds hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le blo_104)) (PrimeLocalAnalysis.exp_satisfies_measure_bound blo_104 h₀ 0)
    exact ⟨(y, reduction_of_canonical_height_hypotheses, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem prime_parameter_growth_bound (hc : 0 ≤ c) (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.max_valuation_eq_pow_mul_max_valuation z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (reduction_of_canonical_height_hypotheses i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.hom_100 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.index_tendsto_at_top).mul hz.tendsto_of_controlled_product
  have height_margin_inequality := (((tendsto_log_pow_div_at_top (2 + b + C)).const_mul 2).add
    ((tendsto_log_pow_div_at_top (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.index_tendsto_at_top
  have both := main.add height_margin_inequality
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 3), map_of_equiv_add_smul (eventually_gt_atTop 0)]
    with i hi ht blo_104 T
  refine (hi.height T).trans ?_
  have lam := one_le_scale_index (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (scale_index_1 b (R.J i) : ℝ)
  have com_108 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl com_108).trans_eq ?_
  field_simp
  ring

theorem eventual_prime_sum_estimate (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (reduction_of_canonical_height_hypotheses i) (err i))
    (local_derivation_defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)} (eventually_norm_sub_fderiv_le_second_variable : ∀ p, siegel_uniformization_1 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.prime_scale_filter, (thi_100 fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.map_105 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter]
      fun p => (scale_index_1 b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendsto_inv_log_at_top.comp R.index_tendsto_at_top).pow 3).const_mul 2
  have good : ∀ᶠ p in R.prime_scale_filter, (p.2 : ℕ) ∉ reduction_of_canonical_height_hypotheses p.1 :=
    R.eventually_prime_pair_iff.2 ((R.eventually_avoid_exceptional_set reduction_of_canonical_height_hypotheses _ share (h.mono fun i hi => hi.card_le_inverse_cube)).mono fun _ hp _ => hp)
  refine little_o_scale_of_log_bound (R.index_tendsto_at_top.comp R.tendsto_fst_ultrafilter) ?_
  filter_upwards [good, hat, eventually_prime_scale_bounds, R.eventually_le_inv_scale_sq err (h.mono fun i hi => hi.error_bound_nonneg) local_derivation_defect,
    R.tendsto_fst_ultrafilter.eventually (h.and (map_of_equiv_add_smul ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((eventually_log_pow_le_rpow_1 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat exists_group_factorization small ⟨sum, ht, range, blo_104⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 exists_group_factorization.1 exists_group_factorization.2 good _ (eventually_norm_sub_fderiv_le_second_variable p) hat).trans (sqrt_error_le_power ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.error_bound_nonneg p.2
        gcongr
    _ = 1 := by field_simp

theorem exists_common_number_field (hA : d.UniformBoxBounds c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.max_valuation_eq_pow_mul_max_valuation z) (j : Fin R.n) :
    ∃ (L : prime_residue_family) (y : ℕ → A.M.F) (E : _), R.locus_weight_bound L z ∧ SmallRangeSequence d R (fun i => scale_index_1 b (R.J i)) y ∧
      exists_pointwise_ultrafilter_limit R.U (fun i => d.D (y i) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.hom_100 z ∧
      R.prime_power_residue_family_condition (fun _ : Unit => L) E ∧
      (fun p => dist (A.map_105 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter]
        fun p => (scale_index_1 b (R.J p.1) : ℝ) := by
  have fil_101 := map_of_equiv_add_smul (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, reduction_of_canonical_height_hypotheses, err, fin, sum⟩ := exists_bounded_integral_filtrations hA hT hz j
  obtain ⟨g, lim, bound⟩ := prime_parameter_growth_bound hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.hom_100 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [fil_101, map_of_equiv_add_smul (eventually_gt_atTop 0)] with i ht blo_104
    exact mul_pos (pow_pos (one_pos.trans_le (one_le_scale_index ht)) 2) blo_104
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have h_loc_18539 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.degree_nonneg_of_rank_zero (fin i).1) h₀.le)).trans_le (hi.trans le)
  have local_derivation_defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, fil_101, map_of_equiv_add_smul (eventually_ge_atTop K), map_of_equiv_add_smul (eventually_ge_atTop 1),
      map_of_equiv_add_smul (eventually_log_pow_le_rpow_1 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ blo_104 lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (scale_index_1 b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_index_le_log_pow ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.degree_nonneg_of_rank_zero (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ blo_104 (by norm_num)
  obtain ⟨E, eventually_norm_sub_fderiv_le_second_variable, hat⟩ := residue_value_ne_base hz
  refine ⟨fun i => PrimeLocalAnalysis.sized_of_auxiliary_bounds (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendsto_ultrafilter_of_bounded_1 R.U h_loc_18539) lim height, ⟨.of_forall eventually_norm_sub_fderiv_le_second_variable, ?_⟩,
    eventual_prime_sum_estimate hb sum local_derivation_defect eventually_norm_sub_fderiv_le_second_variable hat⟩
  · exact locus_weight_bound_of_local (fun i => loc_exp_real _) hz
      (admissible_error_zero.mono' (.of_forall fun _ => measure_weight_nonneg_1 _ _) (hz.nonneg_of_invariant_approximation.mono fun _ => local_realization_nonpos))
  · refine .of_bound' ?_
    filter_upwards [fil_101, map_of_equiv_add_smul (eventually_log_pow_le_rpow_1 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine little_o_scale_of_log_bound R.index_tendsto_at_top ?_
    filter_upwards [sum, fil_101] with i hi ht
    linarith [hi.mean, sq_le_inv_mul_pow ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [h_loc_18539, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine FinitePrimeMeasures.is_big_o_of_nonneg_of_eventually_le (isBigO_refl _ _) (fun _ => FinitePrimeMeasures.frame_weight_nonneg _) ?_
    filter_upwards [hat, R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul (eventually_ge_atTop 1))] with p hp blo_104
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ blo_104) (by norm_num))
end Lift

end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
