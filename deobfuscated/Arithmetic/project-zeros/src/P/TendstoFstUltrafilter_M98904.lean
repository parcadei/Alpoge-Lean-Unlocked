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
  have hJ1 : (1 : ℝ) ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  set n := ⌊R.J i ^ 10⌋₊
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hJ1
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by linarith)
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsub : PrimeLocalAnalysis.RationalUltrascale.prime_window n ⊆ R.exists_group_factorization i := by
    intro P hP
    simp only [PrimeLocalAnalysis.RationalUltrascale.prime_window, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have h_loc_102 := PrimeLocalAnalysis.RationalUltrascale.pow_le_prime_window_card (n := n) hi (by linarith)
  have hc : ((PrimeLocalAnalysis.RationalUltrascale.prime_window n).card : ℝ) ≤ (R.exists_group_factorization i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h0 : 0 ≤ R.J i ^ 9 := pow_nonneg (by linarith) _
  linarith

private theorem eventually_factorization_card_lower_bound :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.exists_group_factorization i).card :=
  Filter.Eventually.and (R.hU (R.blo_104.eventually_ge_atTop 1)) (R.hU R.eventually_factorization_card_lower_bound_1)

private theorem eventually_positive_fiber_card : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.exists_group_factorization i).card :=
  R.eventually_factorization_card_lower_bound.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

private theorem prime_of_mem_factorization {i P : ℕ} (h : P ∈ R.exists_group_factorization i) : P.Prime :=
  (Finset.mem_filter.1 h).2

private theorem mem_spectrum_iff_tendsto_zero {A : Set (ℕ × ℕ)} :
    A ∈ R.field_condition_of_adjoint_spectrum ↔ Tendsto (R.equivariant_prime_family_bound A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def exists_residue_vector_of_nonzero (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.exists_group_factorization i).filter fun P => (i, P) ∉ A

private theorem mem_remaining_primes_iff {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.exists_residue_vector_of_nonzero A i ↔ P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A := by
  classical
  simp [exists_residue_vector_of_nonzero]

private theorem galois_prime_weight_estimate (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.equivariant_prime_family_bound A i = ((R.exists_residue_vector_of_nonzero A i).card : ℝ) / (R.exists_group_factorization i).card := by
  have e : ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.exists_residue_vector_of_nonzero A i) := by
    ext P
    simp [mem_remaining_primes_iff]
  rw [equivariant_prime_family_bound, e, Set.ncard_coe_finset]

private theorem exception_bound_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.equivariant_prime_family_bound A i := by
  unfold equivariant_prime_family_bound
  positivity

private theorem mem_filter_of_eventually_all_fibers {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.exists_group_factorization i, (i, P) ∈ A) : A ∈ R.field_condition_of_adjoint_spectrum := by
  refine R.mem_spectrum_iff_tendsto_zero.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [galois_prime_weight_estimate, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.mem_remaining_primes_iff.1 hP).2 (hi P (R.mem_remaining_primes_iff.1 hP).1))]
  simp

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

theorem first_projection_converges : Tendsto Prod.fst R.field_condition_of_adjoint_spectrum (R.U : Filter ℕ) :=
  fun _ hS => R.mem_filter_of_eventually_all_fibers (Eventually.mono hS fun _ hi _ _ => hi)

theorem tendsto_fst_ultrafilter : Tendsto Prod.fst R.prime_scale_filter (R.U : Filter ℕ) :=
  R.first_projection_converges.comp tendsto_comap

theorem eventually_mem_factorization : ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2 ∈ R.exists_group_factorization p.1 :=
  R.mem_filter_of_eventually_all_fibers (Eventually.of_forall fun _ _ hP => hP)

theorem mem_exp_cover_of_bounds {i P : ℕ} (h : P ∈ R.exists_group_factorization i) (blo_104 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨hI, hP⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hhi : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨hP, Nat.ceil_le.1 h1, hhi, ?_⟩
  have := Nat.le_ceil (R.J i ^ 10)
  exact_mod_cast (hhi.trans (by simp [P₀]; linarith) : (P : ℝ) ≤ 2 * (R.P₀ i : ℝ))

theorem eventually_prime_pair_iff {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.prime_scale_filter, q p) ↔ ∀ᶠ p in R.field_condition_of_adjoint_spectrum, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

theorem eventually_avoid_exceptional_set (reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((reduction_of_canonical_height_hypotheses i).card : ℝ) ≤ δ i * (R.exists_group_factorization i).card) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2 ∉ reduction_of_canonical_height_hypotheses p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.exception_bound_nonneg _)) ?_ hδ
  filter_upwards [h, R.eventually_positive_fiber_card] with i hi hpos
  rw [galois_prime_weight_estimate, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_remaining_primes_iff.1 hP).2

private theorem eventually_not_mem_exceptional_reduction (reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((reduction_of_canonical_height_hypotheses i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, p.2 ∉ reduction_of_canonical_height_hypotheses p.1 := by
  refine R.eventually_avoid_exceptional_set reduction_of_canonical_height_hypotheses (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.blo_104.mono_left R.hU)) ?_
  filter_upwards [h, R.eventually_factorization_card_lower_bound] with i hi ⟨blo_104, hc⟩
  have h_loc_16021 : 0 < R.J i := by linarith
  calc ((reduction_of_canonical_height_hypotheses i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem exists_eventual_diagonal_family (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.field_condition_of_adjoint_spectrum) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.exists_group_factorization i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => {p | ∀ k ≤ n, p ∈ A k}
  have hB : ∀ n, B n ∈ R.field_condition_of_adjoint_spectrum := fun n =>
    (eventually_all_finite (Set.finite_le_nat n)).2 fun k _ => hA k
  obtain ⟨m, hm, hdiag⟩ := exists_weighted_local_family R.U R.hU (fun n i => R.equivariant_prime_family_bound (B n) i ≤ 1 / (n + 1))
    fun n => (R.mem_spectrum_iff_tendsto_zero.1 (hB n)).eventually (ge_mem_nhds (by positivity))
  refine ⟨fun i => (R.exists_group_factorization i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _,
    R.mem_spectrum_iff_tendsto_zero.2 ?_, fun k => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall (R.exception_bound_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
    refine hdiag.mono fun i hi => le_of_eq_of_le ?_ (hi (m i) le_rfl)
    unfold equivariant_prime_family_bound
    congr 3
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    tauto
  · filter_upwards [hm.eventually_ge_atTop k] with i hi P hP
    exact (Finset.mem_filter.1 hP).2 k hi

theorem eventually_inverse_square_bound (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.exists_group_factorization i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let reduction_of_canonical_height_hypotheses : ℕ → Finset ℕ := fun i => (R.exists_group_factorization i).filter fun P => 1 / R.J i ^ 2 < f i P
  have h_loc_20058 := R.eventually_not_mem_exceptional_reduction reduction_of_canonical_height_hypotheses (C := 2) (by norm_num) ?_
  · filter_upwards [h_loc_20058, R.eventually_mem_factorization] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.eventually_factorization_card_lower_bound] with i hi ⟨blo_104, _⟩
  have h_loc_16021 : 0 < R.J i := by linarith
  have hc := prime_interval_estimate.card_large_weights_le (R.exists_group_factorization i) (fun P hP => R.prime_of_mem_factorization hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ blo_104 (by norm_num : 6 ≤ 8)]

theorem eventually_avoid_small_divisors (u : prime_measure_index_1) (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.field_condition_of_adjoint_spectrum, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_loc_20058 := R.eventually_not_mem_exceptional_reduction (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|)
    (by positivity) ?_
  · filter_upwards [h_loc_20058, R.eventually_mem_factorization, R.first_projection_converges.eventually h0] with p h1 h2 h3 hd
    exact h1 (Nat.mem_primeFactors.2 ⟨R.prime_of_mem_factorization h2, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 h3⟩)
  filter_upwards [hC, h0, R.eventually_factorization_card_lower_bound] with i hi hu0 ⟨blo_104, _⟩
  have hc := prime_interval_estimate.scaled_modulus_prime_card_le hu0 hi
  have h_loc_9582 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ blo_104 (by norm_num)
  nlinarith [le_abs_self C, abs_nonneg C]

theorem eventually_le_inv_scale_sq (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.prime_scale_filter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.eventually_inverse_square_bound g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.eventually_prime_pair_iff.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i mul_vec_mem_kernel hi
  refine le_of_eq_of_le ?_ (hi ((R.exists_group_factorization i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.prime_of_mem_factorization hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (mul_vec_mem_kernel _)

theorem eventually_prime_not_dvd (u : prime_measure_index_1) (hu : R.finite_family_count_condition u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.prime_scale_filter, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.eventually_prime_pair_iff.2 ((R.eventually_avoid_small_divisors u hu h0).mono fun _ hp _ => hp)

private theorem eventually_subset_card_lower_bound (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.field_condition_of_adjoint_spectrum) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [R.mem_spectrum_iff_tendsto_zero.1 hS |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.eventually_factorization_card_lower_bound, R.eventually_positive_fiber_card] with i hi ⟨_, hc⟩ hpos
  rw [galois_prime_weight_estimate, div_le_iff₀ hpos] at hi
  have hsub : R.exists_group_factorization i ⊆ S i ∪ R.exists_residue_vector_of_nonzero {p | p.2 ∈ S p.1} i := fun P hP => by
    by_cases hS : P ∈ S i
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (R.mem_remaining_primes_iff.2 ⟨hP, hS⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : ((R.exists_group_factorization i).card : ℝ) ≤ (S i).card + (R.exists_residue_vector_of_nonzero {p | p.2 ∈ S p.1} i).card := by
    exact_mod_cast this
  linarith

private theorem log_power_div_scale_tends_to_zero :
    Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have blo_104 := R.blo_104.mono_left R.hU
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp blo_104
  have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop blo_104
  have := h2.add (h1.const_mul 10)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((blo_104.eventually_gt_atTop 0).mono fun i hi => ?_)
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp
  push_cast
  ring

private theorem eventually_linear_le_ninth_power (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [(R.blo_104.mono_left R.hU).eventually_ge_atTop (max 1 (200 * m * (2 * |w| + 1)))]
    with i hi
  have hJ1 : 1 ≤ R.J i := (le_max_left _ _).trans hi
  have e2 : 200 * (m * (2 * |w| + 1)) ≤ R.J i ^ 8 := by
    linarith [le_max_right 1 (200 * m * (2 * |w| + 1)), le_self_pow₀ hJ1 (by norm_num : 8 ≠ 0)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_loc_16021 : 0 ≤ R.J i := by linarith
  linarith [mul_le_mul_of_nonneg_left e2 h_loc_16021, mul_le_mul_of_nonneg_left hJ1 hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self w) h_loc_16021) hm]

theorem exists_finite_index_families (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.exists_group_factorization i)
    (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.field_condition_of_adjoint_spectrum) (N : ℕ → ℕ) (hN : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N))
    (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧
      (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧
      ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.field_condition_of_adjoint_spectrum := by
    have lie_103 : ∀ᶠ i in (R.U : Filter ℕ), algebraic_relation_of_cofinite_specializations N i ≠ 0 :=
      Eventually.of_forall fun i => Int.natCast_ne_zero.2 (h0 i).ne'
    filter_upwards [hm, R.eventually_avoid_small_divisors (algebraic_relation_of_cofinite_specializations N) hN lie_103] with p h1 h2
    exact Finset.mem_filter.2 ⟨h1, fun hd => h2 (Int.natCast_dvd_natCast.2 hd)⟩
  have key : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧
      (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card →
        ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ)
          ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hc : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_mem_156 : ∀ P ∈ S i, P ∈ R.exists_group_factorization i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hc.1])
      obtain ⟨B, hB1, submodule_independence, finite_module_eq⟩ := prime_interval_estimate.exists_disjoint_large_blocks (S i)
        (fun P hP => R.prime_of_mem_factorization (h_mem_156 P hP)) (by nlinarith [hc.1]) hL
        (fun P hP => Real.log_le_log (by exact_mod_cast (R.prime_of_mem_factorization (h_mem_156 P hP)).pos)
          (R.mem_exp_cover_of_bounds (h_mem_156 P hP) hc.1).2.2.1) m hc.2
      exact ⟨B, hB1, submodule_independence, fun _ => finite_module_eq⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (hc h).elim⟩
  choose B hB1 submodule_independence finite_module_eq using key
  refine ⟨fun b i => B i b, fun b i => (hB1 i b).trans (Finset.filter_subset _ _), submodule_independence,
    fun b i P hP => (Finset.mem_filter.1 (hB1 i b hP)).2, fun b => ?_⟩
  have exi_115 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card := by
    filter_upwards [R.eventually_factorization_card_lower_bound, R.eventually_subset_card_lower_bound S hS, R.eventually_linear_le_ninth_power m w] with i h1 h2 h3
    exact ⟨h1.1, h3.trans h2⟩
  have hlo : Tendsto (fun i => w - L i / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub R.log_power_div_scale_tends_to_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [exi_115] with i hi
    have h_loc_16021 : 0 < R.J i := by linarith [hi.1]
    rw [le_div_iff₀ h_loc_16021, sub_mul, div_mul_cancel₀ _ h_loc_16021.ne']
    linarith [(finite_module_eq i hi b).1]
  · filter_upwards [exi_115] with i hi
    exact (div_le_iff₀ (by linarith [hi.1])).2 (finite_module_eq i hi b).2

end UltrafilterScale

end Ari_102.number_field_zeta_condition
