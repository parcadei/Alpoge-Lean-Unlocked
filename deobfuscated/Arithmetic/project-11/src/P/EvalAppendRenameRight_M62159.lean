module

public import P.Core_M84332
import P.ScaledModulusPrimeCardLe_M42158
import P.PowLePrimeWindowCard_M23878

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def weight_pairing_of_twisted_conjugacy (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def eval_append_rename_right (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def inu_100 (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def SmallRangeSequence (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def exists_valuation_adapted_coordinates (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def FinitePlacePairing (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.exists_valuation_adapted_coordinates n C₀)
end Sc
def valuation_bound_of_canonical_data : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.SmallRangeSequence C}

theorem Sc.SmallRangeSequence.mono {C C' : ℕ} {s : Sc} (h : s.SmallRangeSequence C) (hC : C' ≤ C) : s.SmallRangeSequence C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem eventually_iff_affine_relations {p : Sc → Prop} : (∀ᶠ s in valuation_bound_of_canonical_data, p s) ↔ ∃ C, ∀ s : Sc, s.SmallRangeSequence C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.SmallRangeSequence C} := fun _ _ hC _ hs => Sc.SmallRangeSequence.mono hs hC
  simpa [valuation_bound_of_canonical_data] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem exists_smaller_range_sequence (C : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.SmallRangeSequence C := eventually_iff_affine_relations.2 ⟨C, fun _ h => h⟩
theorem eval_threshold_atom (c : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.t :=
  (exists_smaller_range_sequence ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem aeval_bind_of_aeval_eq (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.t ^ a ≤ s.lam := by
  filter_upwards [eval_threshold_atom c, eval_threshold_atom 0, exists_smaller_range_sequence (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem eventually_le_scale_parameter (c : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.lam := by simpa using aeval_bind_of_aeval_eq c 0
theorem eventually_mul_pow_le_scale (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_scale_parameter c, eventually_le_scale_parameter 0, exists_smaller_range_sequence (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem eventually_le_scale (c : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.J := by simpa using eventually_mul_pow_le_scale c 0
theorem eventually_scale_bounds : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eval_threshold_atom 2, exists_smaller_range_sequence 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem mul_pow_inv_pow_le {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_weighted_shift_le (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.t ^ b * s.eval_append_rename_right (a + b + 1) ≤ s.eval_append_rename_right a := by
  filter_upwards [eval_threshold_atom c, eval_threshold_atom 1] with s hc h1
  exact mul_pow_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_scaled_shift_le (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.lam ^ b * s.inu_100 (a + b + 1) ≤ s.inu_100 a := by
  filter_upwards [eventually_le_scale_parameter c, eventually_le_scale_parameter 1] with s hc h1
  exact mul_pow_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_scale_multiple_le (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.inu_100 1 ≤ s.eval_append_rename_right a := by
  filter_upwards [aeval_bind_of_aeval_eq c a, eval_threshold_atom 1, eventually_le_scale_parameter 1] with s hc ht hl
  have global_bound_of_local_estimates : 0 < s.t ^ a := by positivity
  rw [Sc.inu_100, Sc.eval_append_rename_right, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) global_bound_of_local_estimates, one_mul]
  exact hc
theorem eventually_one_le_scaled_weight (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 1 ≤ s.eval_append_rename_right a * s.lam := by
  filter_upwards [aeval_bind_of_aeval_eq 1 a, eval_threshold_atom 1] with s hc ht
  rw [Sc.eval_append_rename_right, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_pos_and_antitone : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, (∀ a, 0 < s.eval_append_rename_right a) ∧ Antitone s.eval_append_rename_right ∧ (∀ a, 0 < s.inu_100 a) ∧ Antitone s.inu_100 := by
  filter_upwards [eval_threshold_atom 1, eventually_le_scale_parameter 1] with s ht hl
  refine ⟨fun a => by unfold Sc.eval_append_rename_right; positivity, fun a b hab => ?_, fun a => by unfold Sc.inu_100; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem eventually_pairing_and_power_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 20 * s.t ≤ s.FinitePlacePairing n C₀ ∧
    s.FinitePlacePairing n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_le_scale 2, eventually_le_scale (2 ^ (n + 3)), eval_threshold_atom 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have blo_104 : 0 < s.J := by linarith
  have h_le_3282 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hei_109 : s.J ^ N ≤ s.exists_valuation_adapted_coordinates n C₀ := Nat.le_ceil _
  have height_linear_forms_le : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.exists_valuation_adapted_coordinates n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hei_109⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.FinitePlacePairing n C₀ := Real.log_le_log (by positivity) hei_109
  · calc s.FinitePlacePairing n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) height_linear_forms_le
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_log_power_interval {p : Sc → Prop} (h : ∀ᶠ s in valuation_bound_of_canonical_data, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := eventually_iff_affine_relations.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have h_loc_18716 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J blo_104 h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans blo_104
  filter_upwards [h_loc_18716, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J blo_104 h_le_3681 h2 l hl hl'
  have ten_101 : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨h_le_3681, ten_101, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) ten_101) hl' C
    _ ≤ J := by rwa [← pow_mul]

def TupleClosureAxioms (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem TupleClosureAxioms.prime_tuple_value_injective (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : TupleClosureAxioms C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem TupleClosureAxioms.mem_filtered_prime_interval_iff {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : TupleClosureAxioms C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
theorem TupleClosureAxioms.exists_finite_generators_affine_image (C₀ : ℕ) (J : ℝ) : Finite (TupleClosureAxioms C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, TupleClosureAxioms.mem_filtered_prime_interval_iff.2 ⟨p, rfl⟩⟩) fun _ _ h => TupleClosureAxioms.prime_tuple_value_injective C₀ J (Subtype.mk.inj h)
instance (C₀ : ℕ) (J : ℝ) : Finite (TupleClosureAxioms C₀ J) := TupleClosureAxioms.exists_finite_generators_affine_image C₀ J
def prime_measure_cutoff (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem TupleClosureAxioms.elliptic_relation_descent {C₀ : ℕ} {J : ℝ} (T : Finset (TupleClosureAxioms C₀ J)) : T.card ≤ prime_measure_cutoff C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (TupleClosureAxioms.mem_filtered_prime_interval_iff.2 ⟨p, rfl⟩))
    (TupleClosureAxioms.prime_tuple_value_injective C₀ J).injOn
def hol_101 {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : TupleClosureAxioms C₀ J → Prop) : Prop :=
  ∃ reduction_of_canonical_height_hypotheses : Finset ℕ, (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ ε * prime_measure_cutoff C₀ J ∧ ∀ p : TupleClosureAxioms C₀ J, p.1.1 ∉ reduction_of_canonical_height_hypotheses → Q p
namespace hol_101
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : TupleClosureAxioms C₀ J → Prop}
theorem pri_100 (hε : 0 ≤ ε) (h : ∀ p, Q p) : hol_101 ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
theorem mono (h : hol_101 ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : hol_101 ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
theorem dyadic_window_representation (T : Finset (TupleClosureAxioms C₀ J)) (hT : (T.card : ℝ) ≤ ε * prime_measure_cutoff C₀ J) (h : ∀ p ∉ T, Q p) : hol_101 ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
theorem eve_100 (h : hol_101 ε Q) (h' : hol_101 ε' Q') : hol_101 (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have : ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
theorem outside_exception_forall {N : ℕ} {Q : Fin N → TupleClosureAxioms C₀ J → Prop} (h : ∀ i, hol_101 ε (Q i)) :
    hol_101 (N * ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card : ℝ) ≤ ∑ i, ((b i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * prime_measure_cutoff C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * prime_measure_cutoff C₀ J := by simp [mul_assoc]
theorem weighted_finset_estimate (h : hol_101 ε Q) (hε : ε < 1) (hn : 0 < prime_measure_cutoff C₀ J) : ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn' : (0 : ℝ) < prime_measure_cutoff C₀ J := by exact_mod_cast hn
  have hlt : b.card < prime_measure_cutoff C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := TupleClosureAxioms.mem_filtered_prime_interval_iff.1 hq
  exact ⟨p, H p hqb⟩
theorem small_exception_of_bounded_prime_sums (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B) (hB : 2 * B ≤ ε * δ * prime_measure_cutoff C₀ J) :
    hol_101 (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (TupleClosureAxioms C₀ J)
  have hB0 : 0 ≤ B := by simpa using h ∅
  have hM : 0 ≤ ε * prime_measure_cutoff C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have exh_100 : ∀ p : Nat.Primes, 1 ≤ 2 * Real.log (p : ℕ) := fun p => by
    have : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum : ∑ p : TupleClosureAxioms C₀ J, f p.1 ≤ δ * (ε * prime_measure_cutoff C₀ J) :=
    calc ∑ p : TupleClosureAxioms C₀ J, f p.1 ≤ ∑ p : TupleClosureAxioms C₀ J, 2 * (f p.1 * Real.log (p.1 : ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, exh_100 p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p : TupleClosureAxioms C₀ J => p.1, f q * Real.log (q : ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2 * B := by gcongr; exact h _
      _ ≤ δ * (ε * prime_measure_cutoff C₀ J) := by linarith
  exact dyadic_window_representation _ (RationalUltrascale.card_filter_lt_le _ _ (fun p _ => h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
theorem exists_coeff_not_dvd {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * prime_measure_cutoff C₀ J) :
    hol_101 (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m := by
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (RationalUltrascale.scaled_modulus_prime_card_le hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → TupleClosureAxioms C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε)
    (hB : hol_101 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ hol_101 (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (TupleClosureAxioms C₀ J)
  set good : Finset (TupleClosureAxioms C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have h_loc_21451 : (𝔼 θ, ∑ p ∈ good, f θ p) ≤ B * good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := RationalUltrascale.exists_simultaneous_expectation_bound f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ h_loc_21451
  refine ⟨θ, hθ₀, ?_⟩
  have hcard : ((good.filter fun p => 3 * B / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0 : 0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine RationalUltrascale.card_filter_lt_le _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have h_loc_4678 : hol_101 ε fun p => p ∈ good → f θ p ≤ 3 * B / ε := by
    refine dyadic_window_representation _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact TupleClosureAxioms.elliptic_relation_descent good
  exact (h_loc_4678.eve_100 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end hol_101
theorem eventually_ninth_pow_le_bound {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.J ^ 9 ≤ prime_measure_cutoff C₀ s.J := by
  filter_upwards [eventually_le_scale (361 ^ 2)] with s blo_104
  have h1 : 1 ≤ s.J := le_trans (by norm_num) blo_104
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : RationalUltrascale.prime_window m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast tangent_size_one_of_height_axioms)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast rat_norm_inv_two_le_one
    linarith
  have h_le_902 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (RationalUltrascale.pow_le_prime_window_card blo_104 h_le_902).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_prime_weight_pos {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 < prime_measure_cutoff C₀ s.J := by
  filter_upwards [eventually_ninth_pow_le_bound h, eventually_le_scale 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end Ari_102.PrimeLocalAnalysis
