module

public import P.ExistsBoundedCounterexampleCondition_M60024
import P.TendstoUltrafilterOfBounded_M95557
import P.PowLePrimeWindowCard_M23878
import P.ExistsTensorPowerBoundOfMonotone_M58324

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace UltrafilterScale
variable (R : UltrafilterScale)

theorem eventually_factorization_card_lower_bound_1 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.exists_group_factorization i).card := by
  filter_upwards [R.blo_104.eventually_ge_atTop (361 ^ 2)] with i hi
  have blo_104 : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ blo_104
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : PrimeLocalAnalysis.RationalUltrascale.prime_window ⌊R.J i ^ 10⌋₊ ⊆ R.exists_group_factorization i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.exists_group_factorization i).card :=
    (PrimeLocalAnalysis.RationalUltrascale.pow_le_prime_window_card hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) blo_104]

private theorem eventually_factorization_card_lower_bound : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.exists_group_factorization i).card :=
  (index_tendsto_at_top.eventually_ge_atTop 1).and (R.eventually_factorization_card_lower_bound_1.filter_mono R.hU)

private theorem eventually_positive_fiber_card : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.exists_group_factorization i).card := by
  filter_upwards [R.eventually_factorization_card_lower_bound] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem prime_of_mem_factorization {i P : ℕ} (h : P ∈ R.exists_group_factorization i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem mem_spectrum_iff_tendsto_zero {A : Set (ℕ × ℕ)} : A ∈ R.field_condition_of_adjoint_spectrum ↔ Tendsto (R.equivariant_prime_family_bound A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def exists_residue_vector_of_nonzero (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.exists_group_factorization i).filter fun P => (i, P) ∉ A

private theorem mem_remaining_primes_iff {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.exists_residue_vector_of_nonzero A i ↔ P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A := by
  simp [exists_residue_vector_of_nonzero]

private theorem galois_prime_weight_estimate (A : Set (ℕ × ℕ)) (i : ℕ) : R.equivariant_prime_family_bound A i = ((R.exists_residue_vector_of_nonzero A i).card : ℝ) / (R.exists_group_factorization i).card := by
  rw [equivariant_prime_family_bound, ← Set.ncard_coe_finset (R.exists_residue_vector_of_nonzero A i)]
  simp only [← R.mem_remaining_primes_iff, Finset.setOfPred_mem]

private theorem exception_bound_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.equivariant_prime_family_bound A i := by
  unfold equivariant_prime_family_bound
  positivity

private theorem mem_filter_of_eventually_all_fibers {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.exists_group_factorization i, (i, P) ∈ A) :
    A ∈ R.field_condition_of_adjoint_spectrum := by
  refine R.mem_spectrum_iff_tendsto_zero.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have h_loc_19713 : R.exists_residue_vector_of_nonzero A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.mem_remaining_primes_iff.1 hP).2 (hi P (R.mem_remaining_primes_iff.1 hP).1)
  simp [galois_prime_weight_estimate, h_loc_19713]

instance : R.field_condition_of_adjoint_spectrum.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.equivariant_prime_family_bound ∅) (R.U : Filter ℕ) (𝓝 0) := R.mem_spectrum_iff_tendsto_zero.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.equivariant_prime_family_bound ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.eventually_positive_fiber_card.mono fun i hi => ?_)
    have h_loc_19713 : R.exists_residue_vector_of_nonzero ∅ i = R.exists_group_factorization i := Finset.ext fun P => by simp [mem_remaining_primes_iff]
    rw [galois_prime_weight_estimate, h_loc_19713, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.prime_scale_filter.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.field_condition_of_adjoint_spectrum :=
    R.mem_filter_of_eventually_all_fibers (Eventually.of_forall fun _ _ hP => R.prime_of_mem_factorization hP)
  obtain ⟨p, h_mem_2162, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), h_mem_2162⟩

theorem first_projection_converges : Tendsto Prod.fst R.field_condition_of_adjoint_spectrum (R.U : Filter ℕ) := fun _ hS =>
  R.mem_filter_of_eventually_all_fibers (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendsto_fst_ultrafilter : Tendsto Prod.fst R.prime_scale_filter (R.U : Filter ℕ) := R.first_projection_converges.comp tendsto_comap

theorem eventually_mem_factorization : ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2 ∈ R.exists_group_factorization p.1 := R.mem_filter_of_eventually_all_fibers (Eventually.of_forall fun _ _ hP => hP)

theorem mem_exp_cover_of_bounds {i P : ℕ} (h : P ∈ R.exists_group_factorization i) (blo_104 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have height_linear_forms_le : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.prime_of_mem_factorization h, Nat.ceil_le.1 h1, height_linear_forms_le, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := height_linear_forms_le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem eventually_prime_pair_iff {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.prime_scale_filter, q p) ↔ ∀ᶠ p in R.field_condition_of_adjoint_spectrum, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [prime_scale_filter, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem eventually_avoid_exceptional_set (reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((reduction_of_canonical_height_hypotheses i).card : ℝ) ≤ δ i * (R.exists_group_factorization i).card) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2 ∉ reduction_of_canonical_height_hypotheses p.1 := by
  refine R.mem_spectrum_iff_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall (R.exception_bound_nonneg _)) ?_ hδ)
  filter_upwards [h, R.eventually_positive_fiber_card] with i hi hpos
  rw [galois_prime_weight_estimate, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_remaining_primes_iff.1 hP).2

private theorem eventually_not_mem_exceptional_reduction (reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((reduction_of_canonical_height_hypotheses i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2 ∉ reduction_of_canonical_height_hypotheses p.1 := by
  refine R.eventually_avoid_exceptional_set reduction_of_canonical_height_hypotheses (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop index_tendsto_at_top) ?_
  filter_upwards [h, R.eventually_factorization_card_lower_bound] with i hi h_mem_156
  have blo_104 : 0 < R.J i := zero_lt_one.trans_le h_mem_156.1
  calc ((reduction_of_canonical_height_hypotheses i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.exists_group_factorization i).card := mul_le_mul_of_nonneg_left h_mem_156.2 (by positivity)

theorem exists_eventual_diagonal_family (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.field_condition_of_adjoint_spectrum) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.field_condition_of_adjoint_spectrum := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, h_loc_13512⟩ := exists_weighted_local_family R.U R.hU (fun n i => R.equivariant_prime_family_bound (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.mem_spectrum_iff_tendsto_zero.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.exists_group_factorization i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.mem_spectrum_iff_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall (R.exception_bound_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [h_loc_13512] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [galois_prime_weight_estimate, galois_prime_weight_estimate]
    congr 3
    ext P
    simp +contextual [mem_remaining_primes_iff]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem eventually_inverse_square_bound (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.exists_group_factorization i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have h_loc_20058 := R.eventually_not_mem_exceptional_reduction (fun i => (R.exists_group_factorization i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.eventually_factorization_card_lower_bound] with i hi h_mem_156
    have blo_104 : 0 < R.J i := zero_lt_one.trans_le h_mem_156.1
    refine (prime_interval_estimate.card_large_weights_le _ (fun _ => R.prime_of_mem_factorization) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [h_mem_156.1, by norm_num])
  filter_upwards [h_loc_20058, R.eventually_mem_factorization] with p hp h_mem_156
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨h_mem_156, hlt⟩)

theorem eventually_avoid_small_divisors (u : prime_measure_index_1) (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_loc_20058 := R.eventually_not_mem_exceptional_reduction (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.eventually_factorization_card_lower_bound] with i hi eva_108 h_mem_156
    refine (prime_interval_estimate.scaled_modulus_prime_card_le eva_108 hi).trans ?_
    have blo_104 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ h_mem_156.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) blo_104 (zero_le_one.trans h_mem_156.1) (abs_nonneg C)])
  filter_upwards [h_loc_20058, R.eventually_mem_factorization, R.first_projection_converges.eventually h0] with p hp h_mem_156 eva_108 hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.prime_of_mem_factorization h_mem_156, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 eva_108⟩)

theorem eventually_le_inv_scale_sq (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.prime_scale_filter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.exists_group_factorization i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i mul_vec_mem_kernel hi
    refine le_trans (le_of_eq ?_) (hi ((R.exists_group_factorization i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.prime_of_mem_factorization]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (mul_vec_mem_kernel P)]
  refine R.eventually_prime_pair_iff.2 ((R.eventually_inverse_square_bound g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem eventually_prime_not_dvd (u : prime_measure_index_1) (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.prime_scale_filter, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.eventually_prime_pair_iff.2 ((R.eventually_avoid_small_divisors u hu h0).mono fun _ hp _ => hp)

private theorem eventually_subset_card_lower_bound (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.field_condition_of_adjoint_spectrum) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.mem_spectrum_iff_tendsto_zero.1 hS).eventually_le_const one_half_pos, R.eventually_positive_fiber_card, R.eventually_factorization_card_lower_bound]
    with i hi hpos h_mem_156
  rw [galois_prime_weight_estimate, div_le_iff₀ hpos] at hi
  set T := R.exists_residue_vector_of_nonzero {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.exists_group_factorization i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.mem_remaining_primes_iff.2 ⟨hP, hn⟩)
  have hcard : ((R.exists_group_factorization i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [h_mem_156.2]

private theorem log_power_div_scale_tends_to_zero : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have exh_100 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp index_tendsto_at_top
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop index_tendsto_at_top
  refine Tendsto.congr' ?_ (by simpa using hconst.add (exh_100.const_mul 10))
  filter_upwards [index_tendsto_at_top.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem eventually_linear_le_ninth_power (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [index_tendsto_at_top.eventually_ge_atTop 1, index_tendsto_at_top.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem exists_finite_index_families (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.exists_group_factorization i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum)
    (N : ℕ → ℕ) (hN : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.field_condition_of_adjoint_spectrum := by
    filter_upwards [hm, R.eventually_avoid_small_divisors (algebraic_relation_of_cofinite_specializations N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have bounded_field_representation_one : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_mem_156 : ∀ P ∈ S i, P ∈ R.exists_group_factorization i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have exh_100 : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.prime_of_mem_factorization (h_mem_156 P hP)).pos) (R.mem_exp_cover_of_bounds (h_mem_156 P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, h_loc_18941⟩ := prime_interval_estimate.exists_disjoint_large_blocks (S i) (fun P hP => R.prime_of_mem_factorization (h_mem_156 P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL exh_100 m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => h_loc_18941⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj h_loc_18941 using bounded_field_representation_one
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have exi_115 : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.eventually_factorization_card_lower_bound, R.eventually_linear_le_ninth_power m w, R.eventually_subset_card_lower_bound S hS] with i blo_104 h_loc_2028 hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le blo_104.1
    obtain ⟨h1, h2⟩ := h_loc_18941 i blo_104.1 (h_loc_2028.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.log_power_div_scale_tends_to_zero.const_sub w)
    tendsto_const_nhds (exi_115.mono fun _ h => h.1) (exi_115.mono fun _ h => h.2)

end UltrafilterScale

end Ari_102.number_field_zeta_condition
