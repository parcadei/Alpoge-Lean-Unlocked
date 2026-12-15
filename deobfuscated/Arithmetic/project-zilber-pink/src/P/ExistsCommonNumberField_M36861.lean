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

theorem map_of_equiv_add_smul {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) :=
    R.hU (R.blo_104.eventually h)

private theorem eventually_prime_scale {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ p in R.prime_scale_filter, q (R.J p.1) :=
  R.tendsto_fst_ultrafilter.eventually (map_of_equiv_add_smul h)

theorem eventually_prime_scale_bounds :
    ∀ᶠ p in R.prime_scale_filter, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  filter_upwards [eventually_prime_scale (R := R) (eventually_ge_atTop 1), (R.eventually_prime_pair_iff (q :=
      fun p => (p.2 : ℕ) ∈ R.exists_group_factorization p.1)).2 (R.eventually_mem_factorization.mono fun _ hp _ => hp)]
    with p h1 hw
  exact ⟨(R.mem_exp_cover_of_bounds hw h1).2.1, (R.mem_exp_cover_of_bounds hw h1).2.2.1⟩

theorem eventually_scale_le_prime : ∀ᶠ p in R.prime_scale_filter, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_prime_scale (R := R) (eventually_ge_atTop 1), eventually_prime_scale_bounds] with p h1 hw
  exact (le_self_pow₀ h1 (by norm_num)).trans hw.1

theorem frequency_scale_bound (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.prime_scale_filter,
    IndependentSumAdditivity (ζ (R.J p.1) p.2) (exists_integral_lift_of_integer (R.J p.1) (Λ (R.J p.1))) (frequency_weight_1 (R.J p.1) (Λ (R.J p.1))) (scale_index_1 b
        (R.J p.1)) := by
  filter_upwards [eventually_prime_scale hT, eventually_prime_scale_bounds] with p hT hw
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  rw [(hζ p.2 hw.1 hw.2).2]
  refine normalized_moment_sum_bound _ _ (weight_pairing_bounds ht) fun x hx => ⟨(mem x hx).1, (mem x hx).2.trans ?_⟩
  simpa using pow_le_majorant

theorem twisted_pairing_bound (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0
        < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → weight_pairing_of_twisted_conjugacy J * (R.n * exists_integral_lift_of_integer J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (scale_index_1 b J : ℝ) ^ 2 / P ≤
      ε * (scale_index_1 b J : ℝ) ^ 2 := by
  have first : Tendsto (fun J => weight_pairing_of_twisted_conjugacy J * R.n * (exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2)) atTop (𝓝 0) :=
      by
    simpa using (weight_pairing_tendsto_zero.mul_const (R.n : ℝ)).mul hκ
  have second : Tendsto (fun J : ℝ => 9 * |c| * (Real.log J ^ 4 / J)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_at_top 4).const_mul (9 * |c|)
  filter_upwards [hT, first.eventually_lt_const (half_pos hε),
      second.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with J hT h1 h2 blo_104 P hP
  have ht := hT.fil_101
  have exc_100 : (0 : ℝ) < (scale_index_1 b J : ℝ) ^ 2 := by
    have := one_le_scale_index (b := b) ht
    positivity
  have h3 : ((Λ J).card + 1 : ℝ) ≤ 3 * Real.log J ^ 2 := by nlinarith [hT.card]
  have card : ((Λ J).card + 1 : ℝ) ^ 2 ≤ 9 * Real.log J ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  have A : weight_pairing_of_twisted_conjugacy J * (R.n * exists_integral_lift_of_integer J (Λ J)) ≤ ε / 2 * (scale_index_1 b J : ℝ) ^ 2 := by
    have e : weight_pairing_of_twisted_conjugacy J * (R.n * exists_integral_lift_of_integer J (Λ J)) = weight_pairing_of_twisted_conjugacy J * R.n * (exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) *
        (scale_index_1 b J : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1.le exc_100.le
  have B : c * ((Λ J).card + 1) ^ 2 * (scale_index_1 b J : ℝ) ^ 2 / P ≤ ε / 2 * (scale_index_1 b J : ℝ) ^ 2 := by
    calc c * ((Λ J).card + 1) ^ 2 * (scale_index_1 b J : ℝ) ^ 2 / P
        ≤ |c| * (9 * Real.log J ^ 4) * (scale_index_1 b J : ℝ) ^ 2 / J := by
          refine div_le_div₀ (by positivity) ?_ blo_104 hP
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self c) card (by positivity)
              (abs_nonneg c)) exc_100.le
      _ = 9 * |c| * (Real.log J ^ 4 / J) * (scale_index_1 b J : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 * (scale_index_1 b J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2.le exc_100.le
  linarith

theorem frequency_weight_estimate (hT : ∀ᶠ J in atTop, PrimeSumParameters_1 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n →
        ℝ≥0} (k : ℕ) {ε : ℝ} (eva_108 : α ≠ γ)
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.prime_scale_filter,
      independent_sum_pair_condition (ζ (R.J p.1) p.2) (exists_integral_lift_of_integer (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (scale_index_1 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_uniform_prime_constant eva_108 a ha k
  filter_upwards [eventually_prime_scale hT, eventually_prime_scale_bounds, eventually_scale_le_prime, eventually_prime_scale (twisted_pairing_bound hT hκ c hε),
    eventually_prime_scale (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ))] with p hT hw hJP hlo_101 hk
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  have hP : 2 * k + 8 ≤ (p.2 : ℕ) := by exact_mod_cast hk.trans hJP
  have main := hc p.2 (A.res p.2) (weight_pairing_of_twisted_conjugacy (R.J p.1)) (Λ (R.J p.1)) (𝒥 p.2 hw.1 hw.2) (scale_index_1 b (R.J
      p.1))
    (hζ p.2 hw.1 hw.2).1 (weight_pairing_bounds ht).1 (weight_pairing_bounds ht).2 (fun x hx => ⟨(mem x hx).1,
        (mem x hx).2.trans pow_le_majorant⟩) hP
  rw [(hζ p.2 hw.1 hw.2).2]
  intro E N β χ s hE hN hβ hs
  linarith [main E N β χ s hE hN hβ hs, hlo_101 _ hJP]

theorem residue_value_ne_base {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, siegel_uniformization_1 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.prime_scale_filter, (thi_100 fun ω => ∃ α, E p α ω ≠ (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z p.1) 0 ω : ZMod _)) ≤
          (R.J p.1)⁻¹ ^ 4 := by
  choose E hE hle using fun p : ℕ × Nat.Primes => residue_count_le_exp_div (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, hE, ?_⟩
  set K := Real.log (2 ^ (R.n + 1))
  have hK : 0 ≤ K := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have exi_138 : ∀ᶠ J in atTop, ∀ P y : ℝ, 0 ≤ P → P ≤ 2 * J ^ 10 → Real.log J ^ 2 ≤ y →
      2 * P ^ R.n / Real.exp y ≤ J⁻¹ ^ 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10 * R.n + 5 + K),
        eventually_gt_atTop 0]
      with J ht blo_104 P y hP0 hP hy
    have h_loc_17283 : Real.exp (Real.log J) = J := Real.exp_log blo_104
    have exists_hermitian_quadratic_potential : K + (10 * R.n + 4) * Real.log J ≤ Real.log J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 10 * R.n + 5 + K)]
    rw [div_le_iff₀ (Real.exp_pos y)]
    calc 2 * P ^ R.n ≤ 2 * (2 * J ^ 10) ^ R.n := by gcongr
      _ = J⁻¹ ^ 4 * (2 ^ (R.n + 1) * J ^ (10 * R.n + 4)) := by
        field_simp
        ring
      _ = J⁻¹ ^ 4 * Real.exp (K + ((10 * R.n + 4 : ℕ) : ℝ) * Real.log J) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, h_loc_17283]
      _ ≤ J⁻¹ ^ 4 * Real.exp y := by
          gcongr
          push_cast
          linarith
  filter_upwards [eventually_prime_scale exi_138, eventually_prime_scale_bounds, R.tendsto_fst_ultrafilter.eventually hz.1] with p hb hw hm
  have h_loc_8439 : 0 ≤ z p.1 := (by unfold UltrafilterScale.ultrafilter_scale_value; positivity : 0 ≤ R.ultrafilter_scale_value p.1).trans hm
  refine (hle p h_loc_8439).trans ?_
  push_cast
  exact hb _ _ (by positivity) hw.2 hm

theorem little_o_scale_of_log_bound {ι : Type} {l : Filter ι} {J f : ι → ℝ} (blo_104 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (scale_index_1 b (J x) : ℝ) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have exh_100 := Real.tendsto_log_atTop.comp blo_104
  filter_upwards [h, exh_100.eventually_gt_atTop 0, exh_100.eventually_ge_atTop (10 / c)] with x hx h0 h1
  simp only [Function.comp] at h0 h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have small : 10 * (Real.log (J x))⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith [(div_le_iff₀ hc).1 h1]
  calc ‖f x‖ ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b := hx
    _ ≤ c * Real.log (J x) ^ b := by gcongr
    _ ≤ c * scale_index_1 b (J x) := by
      gcongr
      exact pow_le_majorant

theorem sq_le_inv_mul_pow {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  rw [pow_succ' t (k + 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem sqrt_error_le_power {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have u := sq_le_inv_mul_pow ht hb
  have s2 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have key : t ^ 2 * (t ^ b * (2 * t⁻¹ ^ 5)) = 2 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by
    field_simp
  have hu : 0 ≤ t⁻¹ * t ^ b := by positivity
  have matrix_transform_bound_mono_1 : √e ≤ 1 := Real.sqrt_le_one.2 he
  calc 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e)
      = 2 * t ^ 2 * (2 + √e) + 4 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by linear_combination 2 * key
    _ ≤ 2 * t ^ 2 * 3 + 4 * 1 * (t⁻¹ * t ^ b) := by
      gcongr
      linarith
    _ ≤ 10 * t⁻¹ * t ^ b := by nlinarith

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : prime_residue_family} {y : ℕ → A.M.F} {reduction_of_canonical_height_hypotheses : ℕ →
    Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem matrix_span_of_local_relations {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (theta_pair_coordinate : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ x, p i x ∧ q i x then hi.choose else (theta_pair_coordinate i).choose, fun i => ?_,
    h.mono fun i hi => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hi.choose_spec.1, (theta_pair_coordinate i).choose_spec]
  · dsimp only
    split_ifs
    exact hi.choose_spec.2

theorem exists_bounded_integral_filtrations (hA : d.UniformBoxBounds c) (hT : ∀ᶠ J in atTop,
    PrimeSumParameters_1 d b C J (Λ J) (ζ J)) (hz : R.max_valuation_eq_pow_mul_max_valuation z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧
          ∀ᶠ i in (R.U : Filter ℕ),
        PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z
            i) 0) (y i) (reduction_of_canonical_height_hypotheses i)
          (err i) := by
  obtain ⟨stable_subspace_of_commuting_span, c', hc', hmax⟩ := hz
  have good : ∀ᶠ i in (R.U : Filter ℕ), ∃ x : A.M.F × Finset ℕ × (Nat.Primes → ℝ),
      (A.type_a_weight_parity_condition x.1 ∧ weighted_atlas_transform.is_bounded_integral_filtration x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ PrimeSumParameters d c b C (R.J i)
        (exists_integral_lift_of_integer (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z i) 0) x.1 x.2.1 x.2.2 :=
            by
    filter_upwards [map_of_equiv_add_smul hT, stable_subspace_of_commuting_span, hmax, map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop (C :
        ℝ)),
      map_of_equiv_add_smul (eventually_ge_atTop 0)] with i hT stable_subspace_of_commuting_span hmax hC blo_104
    have ht := hT.fil_101
    unfold UltrafilterScale.ultrafilter_scale_value at stable_subspace_of_commuting_span
    have h_loc_8439 : 0 ≤ z i := (by positivity : (0 : ℝ) ≤ Real.log (R.J i) ^ 2).trans stable_subspace_of_commuting_span
    have lo : C * Real.log (R.J i) ≤ z i := by nlinarith
    have hi : z i ≤ 2 * R.J i := by nlinarith
    obtain ⟨y, reduction_of_canonical_height_hypotheses, err, h1, h2⟩ := hT.exists_bounded_filtration_of_box_bounds hA j lo hi (PrimeLocalAnalysis.exp_satisfies_measure_bound blo_104 h_loc_8439
        0)
    exact ⟨(y, reduction_of_canonical_height_hypotheses, err), h1, h2⟩
  obtain ⟨f, hp, hq⟩ := matrix_span_of_local_relations
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.type_a_weight_parity_condition x.1 ∧
        weighted_atlas_transform.is_bounded_integral_filtration x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (fun _ => ⟨(0, ∅, 0), DenseRationalPlaceSystem.type_a_weight_parity_condition.exists_bounded_local_ideal_expansion, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.hei_100 (Nat.zero_le _)⟩) good
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hp, hq⟩

theorem prime_parameter_growth_bound (hc : 0 ≤ c) (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) /
    (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.max_valuation_eq_pow_mul_max_valuation z) (h : ∀ᶠ i in (R.U : Filter ℕ),
        PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (reduction_of_canonical_height_hypotheses i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.hom_100 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have symplectic_pairing_from_rows : Tendsto R.J (R.U : Filter ℕ) atTop := R.blo_104.mono_left R.hU
  have h_loc_12432 := Real.tendsto_log_atTop.comp symplectic_pairing_from_rows
  have t1 : Tendsto (fun i => 1 + 3 / √(Real.log (R.J i))) (R.U : Filter ℕ) (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h_loc_12432)).const_mul
        3).const_add 1
    simpa [div_eq_mul_inv] using this
  have tendsto_padic_of_pow_dvd_sub : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.hom_100 z)) := by
    obtain ⟨stable_subspace_of_commuting_span, c', hc', hmax⟩ := hz
    have box : ∀ᶠ i in (R.U : Filter ℕ), z i / R.J i ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [stable_subspace_of_commuting_span, hmax, map_of_equiv_add_smul (eventually_gt_atTop 0)] with i h1 h2 blo_104
      unfold UltrafilterScale.ultrafilter_scale_value at h1
      exact ⟨div_nonneg ((sq_nonneg _).trans h1) blo_104.le, (div_le_iff₀ blo_104).2 (by nlinarith)⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => z i / R.J i)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have h_loc_18905 : Tendsto (fun i => 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b *
      Real.log (R.J i) ^ C +
      2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 *
          R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    have up : Tendsto (fun J : ℝ => 2 * (Real.log J ^ (b + C + 2) / J) + 4 * c * (Real.log J ^ (2 *
        b + 12) / J))
        atTop (𝓝 0) := by
      simpa using ((tendsto_log_pow_div_at_top _).const_mul 2).add ((tendsto_log_pow_div_at_top _).const_mul (4 *
          c))
    refine squeeze_zero' ?_ ?_ (up.comp symplectic_pairing_from_rows)
    · filter_upwards [map_of_equiv_add_smul (eventually_gt_atTop 0),
        map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 0)]
        with i blo_104 ht
      positivity
    · filter_upwards [map_of_equiv_add_smul (eventually_gt_atTop 0),
        map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
        with i blo_104 ht
      have hl : (1 : ℝ) ≤ (scale_index_1 b (R.J i) : ℝ) ^ 2 := one_le_pow₀ (one_le_scale_index ht)
      calc _ ≤ 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b * Real.log (R.J i) ^ C +
            2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / R.J i :=
            div_le_div_of_nonneg_left (by positivity) blo_104 (le_mul_of_one_le_left blo_104.le hl)
        _ = _ := by
          simp only [Function.comp]
          ring
  have lim := (((t1.mul_const ((j : ℝ) + 1)).mul (hκ.comp symplectic_pairing_from_rows)).mul tendsto_padic_of_pow_dvd_sub).add h_loc_18905
  rw [one_mul, add_zero] at lim
  refine ⟨_, lim, ?_⟩
  filter_upwards [h, map_of_equiv_add_smul (eventually_gt_atTop 0),
      map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
    with i hs blo_104 ht T
  have hl : (0 : ℝ) < (scale_index_1 b (R.J i) : ℝ) := zero_lt_one.trans_le (one_le_scale_index ht)
  refine (hs.height T).trans (le_of_eq ?_)
  simp only [Function.comp]
  field_simp

theorem eventual_prime_sum_estimate (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ),
    PrimeSumParameters d c b C (R.J i) (exists_integral_lift_of_integer (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (reduction_of_canonical_height_hypotheses i) (err i))
    (local_derivation_defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
        R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)} (eventually_norm_sub_fderiv_le_second_variable : ∀ p,
        siegel_uniformization_1 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.prime_scale_filter, (thi_100 fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.map_105 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter]
      fun p => (scale_index_1 b (R.J p.1) : ℝ) := by
  have symplectic_pairing_from_rows : Tendsto R.J (R.U : Filter ℕ) atTop := R.blo_104.mono_left R.hU
  have h_loc_12776 : ∀ᶠ p in R.prime_scale_filter, (p.2 : ℕ) ∉ reduction_of_canonical_height_hypotheses p.1 := by
    have hδ : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_inv_log_at_top.comp symplectic_pairing_from_rows).pow 3).const_mul 2
    have := R.eventually_avoid_exceptional_set reduction_of_canonical_height_hypotheses _ hδ (h.mono fun i hi => hi.card_le_inverse_cube)
    exact (R.eventually_prime_pair_iff (q := fun p => (p.2 : ℕ) ∉ reduction_of_canonical_height_hypotheses p.1)).2 (this.mono fun _ hp _ => hp)
  have small : ∀ᶠ p in R.prime_scale_filter, err p.1 p.2 ≤ 1 / R.J p.1 ^ 2 :=
    R.eventually_le_inv_scale_sq err (h.mono fun i hi => hi.error_bound_nonneg) local_derivation_defect
  refine little_o_scale_of_log_bound (symplectic_pairing_from_rows.comp R.tendsto_fst_ultrafilter) ?_
  filter_upwards [R.tendsto_fst_ultrafilter.eventually h, eventually_prime_scale_bounds, h_loc_12776, small, hat,
    eventually_prime_scale (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3),
    eventually_prime_scale (R := R) (eventually_log_pow_le_rpow_1 (b + 5) one_pos), eventually_prime_scale (R :=
        R) (eventually_ge_atTop 8)]
    with p hs hw h_loc_9509 hlo_101 hp ht ten_101 h_loc_9582
  have blo_104 : 0 < R.J p.1 := by linarith
  rw [Real.rpow_one] at ten_101
  have he : 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ 1 := by
    have e0 := hs.error_bound_nonneg p.2
    calc _ ≤ 8 * R.J p.1 * (1 / R.J p.1 ^ 2) := by gcongr
      _ = 8 / R.J p.1 := by field_simp
      _ ≤ 1 := (div_le_one blo_104).2 h_loc_9582
  rw [abs_of_nonneg dist_nonneg]
  exact (hs.red p.2 hw.1 hw.2 h_loc_9509 (E p) (eventually_norm_sub_fderiv_le_second_variable p) hp).trans (sqrt_error_le_power ht hb he)

theorem exists_common_number_field (hA : d.UniformBoxBounds c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop,
    PrimeSumParameters_1 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => exists_integral_lift_of_integer J (Λ J) / (scale_index_1 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.max_valuation_eq_pow_mul_max_valuation z) (j :
        Fin R.n) :
    ∃ (L : prime_residue_family) (y : ℕ → A.M.F) (E : _), R.locus_weight_bound L z ∧ SmallRangeSequence d R (fun i => scale_index_1 b (R.J i)) y ∧
      exists_pointwise_ultrafilter_limit R.U (fun i => d.D (y i) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.hom_100 z ∧
      R.prime_power_residue_family_condition (fun _ : Unit => L) E ∧
      (fun p => dist (A.map_105 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter]
        fun p => (scale_index_1 b (R.J p.1) : ℝ) := by
  obtain ⟨y, reduction_of_canonical_height_hypotheses, err, hy, hs⟩ := exists_bounded_integral_filtrations hA hT hz j
  obtain ⟨g, hg, hle⟩ := prime_parameter_growth_bound hA.nonneg hκ hz hs
  obtain ⟨E, eventually_norm_sub_fderiv_le_second_variable, hat⟩ := residue_value_ne_base hz
  have symplectic_pairing_from_rows : Tendsto R.J (R.U : Filter ℕ) atTop := R.blo_104.mono_left R.hU
  set M := |((j : ℝ) + 1) * κ * R.hom_100 z| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have gb : ∀ᶠ i in (R.U : Filter ℕ), g i ≤ M :=
    hg.eventually_le_const (by simp only [M]; linarith [le_abs_self (((j : ℝ) + 1) * κ * R.hom_100 z)])
  have h_le_528 : ∀ i, 0 ≤ d.D (y i) := fun i => d.degree_nonneg_of_rank_zero (hy i).1
  have base : ∀ᶠ i in (R.U : Filter ℕ), 0 < (scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i ∧
      d.D (y i) ≤ M * ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) ∧ ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ M * ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hle, gb, map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        map_of_equiv_add_smul (eventually_gt_atTop 0)]
      with i hi hg hl blo_104
    have pos : 0 < (scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i := by
      have := one_le_scale_index (b := b) hl
      positivity
    have all T := (hi T).trans (mul_le_mul_of_nonneg_right hg pos.le)
    exact ⟨pos, by simpa using all ∅, all⟩
  have local_derivation_defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
      R.J i ^ 4 := by
    filter_upwards [base, map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        map_of_equiv_add_smul (eventually_ge_atTop M),
      map_of_equiv_add_smul (eventually_log_pow_le_rpow_1 (2 * b + 2) one_pos)] with i hb hl blo_104 ten_101 T
    rw [Real.rpow_one] at ten_101
    have hJ1 : 1 ≤ R.J i := hM.trans blo_104
    have exists_square_decomposition_of_quartic : (scale_index_1 b (R.J i) : ℝ) ^ 2 ≤ R.J i :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_index_le_log_pow hl) 2).trans
        (by rw [← pow_mul]; convert ten_101 using 2; ring)
    calc _ ≤ M * ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i) := by linarith [hb.2.2 T, h_le_528 i]
      _ ≤ R.J i * (R.J i * R.J i) := by gcongr
      _ ≤ R.J i ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤
          R.J i * (R.J i * R.J i))]
  refine ⟨fun i => PrimeLocalAnalysis.sized_of_auxiliary_bounds (z i) 0, y, E, ⟨fun _ i => loc_exp_real (z i), fun _ => hz, ?_⟩,
    ⟨fun i => (hy i).1, ⟨fun i => ⌊Real.log (R.J i) ^ (b + 5)⌋₊, fun i => (hy i).2, ?_⟩, ?_, ?_⟩,
        ?_,
    ⟨.of_forall eventually_norm_sub_fderiv_le_second_variable, ?_⟩, eventual_prime_sum_estimate hb hs local_derivation_defect eventually_norm_sub_fderiv_le_second_variable hat⟩
  ·
    refine (isBigO_zero (fun i => 1 / R.J i) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz.1] with i hi
    unfold UltrafilterScale.ultrafilter_scale_value at hi
    rw [FinitePrimeMeasures.product_measure_weight_map (loc_exp_real (z i))]
    exact (le_antisymm (local_realization_nonpos ((sq_nonneg _).trans hi)) (Real.iSup_nonneg fun _ => abs_nonneg
        _)).symm
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [map_of_equiv_add_smul (eventually_log_pow_le_rpow_1 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10)),
      map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 0)] with i h h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.floor_le (by positivity)).trans (h.trans (Real.le_norm_self _))
  ·
    refine little_o_scale_of_log_bound symplectic_pairing_from_rows ?_
    filter_upwards [hs, map_of_equiv_add_smul (Real.tendsto_log_atTop.eventually_ge_atTop 3)] with i hi hl
    have := sq_le_inv_mul_pow hl hb
    have : 0 ≤ (Real.log (R.J i))⁻¹ * Real.log (R.J i) ^ b := by positivity
    nlinarith [hi.mean]
  ·
    refine IsBigO.of_bound M ?_
    filter_upwards [base] with i hi
    rw [Real.norm_of_nonneg (h_le_528 i), Real.norm_of_nonneg hi.1.le]
    exact hi.2.1
  ·
    have box : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 *
        R.J i) ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [base] with i hi
      exact ⟨div_nonneg (h_le_528 i) hi.1.le, (div_le_iff₀ hi.1).2 hi.2.1⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (R.U.map fun i => d.D (y i) / ((scale_index_1 b (R.J i) : ℝ) ^ 2 * R.J i))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    refine le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨a, ha⟩) hg ?_
    filter_upwards [hle, base] with i hi hb
    exact (div_le_iff₀ hb.1).2 (by simpa using hi ∅)
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hat, eventually_prime_scale (R := R) (eventually_ge_atTop 1)] with p hp blo_104
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact MeasureTheory.measureReal_nonneg), one_mul,
        one_div]
    refine hp.trans ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ blo_104) (by
        norm_num)).trans ?_)
    simpa using le_abs_self (R.J p.1)⁻¹
end Lift

end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
