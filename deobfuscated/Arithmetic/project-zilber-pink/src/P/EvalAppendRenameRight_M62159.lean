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
  obtain ⟨h1, h2, h3⟩ := h
  have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
  have hl : 1 ≤ s.lam := by
    refine le_trans ?_ h2
    rcases C.eq_zero_or_pos with rfl | h0
    · simp
    · exact one_le_pow₀ (le_trans (by exact_mod_cast h0) h1)
  refine ⟨hC'.trans h1, ?_, (pow_le_pow_right₀ hl hC).trans h3⟩
  rcases C'.eq_zero_or_pos with rfl | h0
  · simpa using hl
  · exact (pow_le_pow_right₀ (le_trans (by exact_mod_cast h0) (hC'.trans h1)) hC).trans h2
private theorem small_range_filter_has_basis : valuation_bound_of_canonical_data.HasBasis (fun _ => True) fun C => {s : Sc | s.SmallRangeSequence C} :=
  hasBasis_iInf_principal fun a b =>
    ⟨max a b, fun _ h => h.mono (le_max_left _ _), fun _ h => h.mono (le_max_right _ _)⟩
theorem eventually_iff_affine_relations {p : Sc → Prop} : (∀ᶠ s in valuation_bound_of_canonical_data, p s) ↔ ∃ C, ∀ s : Sc, s.SmallRangeSequence C → p s := by
  simp [small_range_filter_has_basis.eventually_iff]
theorem exists_smaller_range_sequence (C : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.SmallRangeSequence C := eventually_iff_affine_relations.2 ⟨C, fun _ h => h⟩
theorem eval_threshold_atom (c : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.t :=
  eventually_iff_affine_relations.2 ⟨⌈c⌉₊, fun _ h => (Nat.le_ceil c).trans h.1⟩
private theorem mul_pow_le_of_mul_le {c x y : ℝ} {a : ℕ} (hc : c ≤ x) (hx : 0 ≤ x) (h : x ^ (a + 1) ≤ y) :
    c * x ^ a ≤ y :=
  ((mul_le_mul_of_nonneg_right hc (pow_nonneg hx a)).trans_eq (pow_succ' x a).symm).trans h
theorem aeval_bind_of_aeval_eq (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.t ^ a ≤ s.lam := by
  filter_upwards [eval_threshold_atom c, exists_smaller_range_sequence (a + 1)] with s h1 h2
  exact mul_pow_le_of_mul_le h1 (le_trans (by positivity) h2.1) h2.2.1
theorem eventually_le_scale_parameter (c : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.lam :=
  (aeval_bind_of_aeval_eq c 0).mono fun s h => by simpa using h
theorem eventually_mul_pow_le_scale (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_scale_parameter c, exists_smaller_range_sequence (a + 1)] with s h1 h2
  exact mul_pow_le_of_mul_le h1 ((pow_nonneg (le_trans (by positivity) h2.1) _).trans h2.2.1) h2.2.2
theorem eventually_le_scale (c : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c ≤ s.J := (eventually_mul_pow_le_scale c 0).mono fun s h => by simpa using h
theorem eventually_scale_bounds : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [exists_smaller_range_sequence 2] with s ⟨h1, h2, h3⟩
  have h_loc_21736 : (2 : ℝ) ≤ s.t := by simpa using h1
  exact ⟨h_loc_21736, by nlinarith, by nlinarith [show (1 : ℝ) ≤ s.lam by nlinarith]⟩
private theorem mul_pow_inv_pow_le {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a := by
  rw [show c * x ^ b * x⁻¹ ^ (a + b + 1) = c / x * x⁻¹ ^ a by
    simp only [inv_pow, pow_add, pow_one]; field_simp]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hx).2 hc)
theorem eventually_weighted_shift_le (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.t ^ b * s.eval_append_rename_right (a + b + 1) ≤ s.eval_append_rename_right a := by
  filter_upwards [eval_threshold_atom c, eventually_scale_bounds] with s h1 h2
  exact mul_pow_inv_pow_le (by linarith [h2.1]) h1 b a
theorem eventually_scaled_shift_le (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.lam ^ b * s.inu_100 (a + b + 1) ≤ s.inu_100 a := by
  filter_upwards [eventually_le_scale_parameter c, eventually_scale_bounds] with s h1 h2
  exact mul_pow_inv_pow_le (by linarith [h2.1, h2.2.1]) h1 b a
theorem eventually_scale_multiple_le (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, c * s.inu_100 1 ≤ s.eval_append_rename_right a := by
  filter_upwards [aeval_bind_of_aeval_eq c a, eventually_scale_bounds] with s h1 h2
  simp only [Sc.eval_append_rename_right, Sc.inu_100, pow_one, inv_pow, ← div_eq_mul_inv]
  rwa [div_le_iff₀ (by linarith [h2.1, h2.2.1]), inv_mul_eq_div,
    le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
theorem eventually_one_le_scaled_weight (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 1 ≤ s.eval_append_rename_right a * s.lam := by
  filter_upwards [aeval_bind_of_aeval_eq 1 a, eventually_scale_bounds] with s h1 h2
  rw [Sc.eval_append_rename_right, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
  simpa using h1
private theorem inv_pow_add_bounds {x : ℝ} (h : 1 ≤ x) : (∀ a, 0 < x⁻¹ ^ a) ∧ Antitone (x⁻¹ ^ ·) :=
  ⟨fun a => pow_pos (inv_pos.2 (by linarith)) a, fun _ _ hmn =>
    pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h) hmn⟩
theorem eventually_pos_and_antitone :
    ∀ᶠ s : Sc in valuation_bound_of_canonical_data, (∀ a, 0 < s.eval_append_rename_right a) ∧ Antitone s.eval_append_rename_right ∧ (∀ a, 0 < s.inu_100 a) ∧ Antitone s.inu_100 := by
  filter_upwards [eventually_scale_bounds] with s h
  exact ⟨(inv_pow_add_bounds (by linarith [h.1])).1, (inv_pow_add_bounds (by linarith [h.1])).2,
    (inv_pow_add_bounds (by linarith [h.1, h.2.1])).1, (inv_pow_add_bounds (by linarith [h.1, h.2.1])).2⟩
theorem eventually_pairing_and_power_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 20 * s.t ≤ s.FinitePlacePairing n C₀ ∧
    s.FinitePlacePairing n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧
      (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n C₀ := by
  filter_upwards [eventually_scale_bounds, eventually_le_scale (2 ^ (n + 3))] with s h1 h2
  have blo_104 : 2 ≤ s.J := by linarith [h1.1, h1.2.1, h1.2.2]
  have hK : 0 < s.J ^ ((n + 4) * C₀ + 20) := pow_pos (by linarith) _
  have hb : s.J ^ ((n + 4) * C₀ + 20) ≤ s.exists_valuation_adapted_coordinates n C₀ := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · calc 20 * s.t ≤ (((n + 4) * C₀ + 20 : ℕ) : ℝ) * s.t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (by linarith [h1.1])
      _ = Real.log (s.J ^ ((n + 4) * C₀ + 20)) := by rw [Real.log_pow]; rfl
      _ ≤ s.FinitePlacePairing n C₀ := Real.log_le_log hK hb
  · calc s.FinitePlacePairing n C₀ ≤ Real.log (s.J ^ ((n + 4) * C₀ + 20 + 1)) := by
          refine Real.log_le_log (hK.trans_le hb) ?_
          have : (s.exists_valuation_adapted_coordinates n C₀ : ℝ) < s.J ^ ((n + 4) * C₀ + 20) + 1 := Nat.ceil_lt_add_one hK.le
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left blo_104 hK.le, one_le_pow₀ (show 1 ≤ s.J by linarith)
            (n := (n + 4) * C₀ + 20)]
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow]; push_cast; ring_nf; rfl
  · calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * s.J ^ (C₀ * (n + 3) + 20) := by ring
      _ ≤ s.J ^ C₀ * s.J ^ (C₀ * (n + 3) + 20) := by
          gcongr
          exact h2.trans (le_self_pow₀ (by linarith) (by omega))
      _ = s.J ^ ((n + 4) * C₀ + 20) := by ring
      _ ≤ s.exists_valuation_adapted_coordinates n C₀ := hb
theorem eventually_log_power_interval {p : Sc → Prop} (h : ∀ᶠ s in valuation_bound_of_canonical_data, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := eventually_iff_affine_relations.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).bound one_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop (C + 2), eventually_ge_atTop 0]
    with J blo_104 hL h_loc_16021 l level_ne_one exc_100
  have hL2 : (2 : ℝ) ≤ Real.log J := le_trans (by simp) hL
  have hei_109 : Real.log J ^ C ≤ l := by
    refine le_trans ?_ level_ne_one
    rw [le_div_iff₀ two_pos]
    calc Real.log J ^ C * 2 ≤ Real.log J ^ C * Real.log J := by gcongr
      _ = Real.log J ^ (C + 1) := (pow_succ _ _).symm
      _ ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
  refine hC ⟨J, l⟩ ⟨by show (C : ℝ) ≤ Real.log J; linarith, hei_109, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C :=
      pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ _).trans hei_109) exc_100 C
    _ = Real.log J ^ (b * C) := (pow_mul _ _ _).symm
    _ ≤ J := (le_abs_self _).trans (by simpa [abs_of_nonneg h_loc_16021] using blo_104)
def TupleClosureAxioms (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem TupleClosureAxioms.prime_tuple_value_injective (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : TupleClosureAxioms C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem TupleClosureAxioms.mem_filtered_prime_interval_iff {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : TupleClosureAxioms C₀ J, p.1.1 = q := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨⟨⟨p, hp⟩, h1, h2⟩, rfl⟩
    exact ⟨⟨h1, (Nat.le_floor_iff' hp.ne_zero).2 h2⟩, hp⟩
theorem TupleClosureAxioms.exists_finite_generators_affine_image (C₀ : ℕ) (J : ℝ) : Finite (TupleClosureAxioms C₀ J) :=
  Finite.of_injective (β := (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime)
    (fun p => ⟨p.1.1, TupleClosureAxioms.mem_filtered_prime_interval_iff.2 ⟨p, rfl⟩⟩)
    fun _ _ h => TupleClosureAxioms.prime_tuple_value_injective C₀ J (congrArg Subtype.val h :)
instance (C₀ : ℕ) (J : ℝ) : Finite (TupleClosureAxioms C₀ J) := TupleClosureAxioms.exists_finite_generators_affine_image C₀ J
def prime_measure_cutoff (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem TupleClosureAxioms.elliptic_relation_descent {C₀ : ℕ} {J : ℝ} (T : Finset (TupleClosureAxioms C₀ J)) : T.card ≤ prime_measure_cutoff C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => TupleClosureAxioms.mem_filtered_prime_interval_iff.2 ⟨p, rfl⟩)
    (TupleClosureAxioms.prime_tuple_value_injective C₀ J).injOn
def hol_101 {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : TupleClosureAxioms C₀ J → Prop) : Prop :=
  ∃ reduction_of_canonical_height_hypotheses : Finset ℕ, (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ ε * prime_measure_cutoff C₀ J ∧ ∀ p : TupleClosureAxioms C₀ J, p.1.1 ∉ reduction_of_canonical_height_hypotheses → Q p
namespace hol_101
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : TupleClosureAxioms C₀ J → Prop}
theorem pri_100 (hε : 0 ≤ ε) (h : ∀ p, Q p) : hol_101 ε Q :=
  ⟨∅, by simpa using mul_nonneg hε (Nat.cast_nonneg (prime_measure_cutoff C₀ J)), fun p _ => h p⟩
theorem mono (h : hol_101 ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : hol_101 ε' Q' :=
  let ⟨reduction_of_canonical_height_hypotheses, hb, hq⟩ := h
  ⟨reduction_of_canonical_height_hypotheses, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (hq p hp)⟩
theorem dyadic_window_representation (T : Finset (TupleClosureAxioms C₀ J)) (hT : (T.card : ℝ) ≤ ε * prime_measure_cutoff C₀ J)
    (h : ∀ p ∉ T, Q p) : hol_101 ε Q :=
  ⟨T.image fun p => p.1.1, (Nat.cast_le.2 Finset.card_image_le).trans hT,
    fun p hp => h p fun hT' => hp (Finset.mem_image_of_mem _ hT')⟩
theorem eve_100 (h : hol_101 ε Q) (h' : hol_101 ε' Q') : hol_101 (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, hq⟩ := h
  obtain ⟨b', hb', hq'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · calc ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ (ε + ε') * prime_measure_cutoff C₀ J := by rw [add_mul]; exact add_le_add hb hb'
  · simp only [Finset.mem_union, not_or] at hp
    exact ⟨hq p hp.1, hq' p hp.2⟩
theorem outside_exception_forall {N : ℕ} {Q : Fin N → TupleClosureAxioms C₀ J → Prop} (h : ∀ i, hol_101 ε (Q i)) :
    hol_101 (N * ε) fun p => ∀ i, Q i p := by
  choose reduction_of_canonical_height_hypotheses hb hq using h
  refine ⟨Finset.univ.biUnion reduction_of_canonical_height_hypotheses, ?_,
    fun p hp i => hq i p fun h => hp (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)⟩
  calc ((Finset.univ.biUnion reduction_of_canonical_height_hypotheses).card : ℝ) ≤ ∑ i, ((reduction_of_canonical_height_hypotheses i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * prime_measure_cutoff C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * prime_measure_cutoff C₀ J := by simp; ring
theorem weighted_finset_estimate (h : hol_101 ε Q) (hε : ε < 1) (hn : 0 < prime_measure_cutoff C₀ J) : ∃ p, Q p := by
  obtain ⟨reduction_of_canonical_height_hypotheses, hb, hq⟩ := h
  have : reduction_of_canonical_height_hypotheses.card < prime_measure_cutoff C₀ J := mod_cast hb.trans_lt (mul_lt_of_lt_one_left (mod_cast hn) hε)
  obtain ⟨q, hq', hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  obtain ⟨p, rfl⟩ := TupleClosureAxioms.mem_filtered_prime_interval_iff.1 hq'
  exact ⟨p, hq p hqb⟩
theorem small_exception_of_bounded_prime_sums (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B)
    (hB : 2 * B ≤ ε * δ * prime_measure_cutoff C₀ J) :
    hol_101 (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (TupleClosureAxioms C₀ J)
  set T := Finset.univ.filter fun p : TupleClosureAxioms C₀ J => δ < f p.1
  refine dyadic_window_representation T ?_ fun p hp => by simpa [T] using hp
  have key : (T.card : ℝ) * (δ / 2) ≤ B := calc
    (T.card : ℝ) * (δ / 2) = ∑ _p ∈ T, δ / 2 := by simp
    _ ≤ ∑ p ∈ T, f p.1 * Real.log (p.1 : ℕ) := Finset.sum_le_sum fun p hp => by
        have hf : δ < f p.1 := (Finset.mem_filter.1 hp).2
        have hl : Real.log 2 ≤ Real.log (p.1 : ℕ) :=
          Real.log_le_log two_pos (by exact_mod_cast p.1.2.two_le)
        nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_left hl hδ.le]
    _ = ∑ q ∈ T.image (·.1), f q * Real.log (q : ℕ) :=
        (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
          fun _ _ _ _ => Subtype.ext).symm
    _ ≤ B := h _
  nlinarith
theorem exists_coeff_not_dvd {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * prime_measure_cutoff C₀ J) :
    hol_101 (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m :=
  ⟨m.natAbs.primeFactors, (RationalUltrascale.scaled_modulus_prime_card_le (Int.natAbs_ne_zero.2 hm)).trans
      (by simpa using h),
    fun p hp hd => hp (Nat.mem_primeFactors.2
      ⟨p.1.2, Int.ofNat_dvd_left.1 hd, Int.natAbs_ne_zero.2 hm⟩)⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → TupleClosureAxioms C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀)
    (hε : 0 < ε) (hB : hol_101 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ hol_101 (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (TupleClosureAxioms C₀ J)
  set G := Finset.univ.filter fun p : TupleClosureAxioms C₀ J => (𝔼 θ, f θ p) ≤ B
  obtain ⟨θ, h1, h2⟩ := RationalUltrascale.exists_simultaneous_expectation_bound f₀ (fun θ => ∑ p ∈ G, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ (B := G.card * B) (by
      rw [Finset.expect_sum_comm]
      simpa using Finset.sum_le_sum fun p (hp : p ∈ G) =>
        (by simpa [G] using hp : (𝔼 θ, f θ p) ≤ B))
  refine ⟨θ, h1, ?_⟩
  rcases lt_or_ge B 0 with hB0 | hB0
  · exact hB.mono (by linarith) fun p hp =>
      absurd (Finset.expect_nonneg fun θ _ => h θ p) (by linarith)
  refine ((dyadic_window_representation (G.filter fun p : TupleClosureAxioms C₀ J => 3 * B / ε < f θ p) ?_
    (Q := fun p => (𝔼 θ, f θ p) ≤ B → f θ p ≤ 3 * B / ε) ?_).eve_100 hB).mono le_rfl
      fun p hp => hp.1 hp.2
  · refine RationalUltrascale.card_filter_lt_le G _ (fun p _ => h θ p) (by positivity) (by positivity) ?_
    calc ∑ p ∈ G, f θ p ≤ 3 * (G.card * B) := h2
      _ ≤ 3 * (prime_measure_cutoff C₀ J * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast TupleClosureAxioms.elliptic_relation_descent G) hB0) (by norm_num)
      _ = 3 * B / ε * (ε * prime_measure_cutoff C₀ J) := by field_simp
  · exact fun p hp h_monic_25 => by simpa [G, h_monic_25] using hp
end hol_101
theorem eventually_ninth_pow_le_bound {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, s.J ^ 9 ≤ prime_measure_cutoff C₀ s.J := by
  filter_upwards [eventually_le_scale (361 ^ 2)] with s blo_104
  have hx : s.J ^ 10 ≤ s.J ^ C₀ := pow_le_pow_right₀ (le_trans (by norm_num) blo_104) h
  have h2 : (2 : ℝ) ≤ s.J ^ C₀ :=
    le_trans (by linarith) ((le_self_pow₀ (le_trans (by norm_num) blo_104) (by norm_num)).trans hx)
  refine (RationalUltrascale.pow_le_prime_window_card (n := ⌊s.J ^ C₀⌋₊) blo_104 (hx.trans ?_)).trans
    (Nat.cast_le.2 (Finset.card_le_card ?_))
  · linarith [Nat.lt_floor_add_one (s.J ^ C₀)]
  · intro q hq
    simp only [RationalUltrascale.prime_window, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    refine ⟨⟨Nat.ceil_le.2 ((Nat.lt_floor_add_one _).le.trans ?_), Nat.le_floor ?_⟩, hq.2⟩
    · exact_mod_cast Nat.succ_le_of_lt hq.1.1
    · calc (q : ℝ) ≤ (2 * ⌊s.J ^ C₀⌋₊ : ℕ) := by exact_mod_cast hq.1.2
        _ ≤ 2 * s.J ^ C₀ := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ s.J ^ C₀)]
theorem eventually_prime_weight_pos {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 0 < prime_measure_cutoff C₀ s.J := by
  filter_upwards [eventually_ninth_pow_le_bound h, eventually_scale_bounds] with s h1 h2
  exact_mod_cast (pow_pos (by linarith [h2.1, h2.2.1, h2.2.2]) 9).trans_le h1
end Ari_102.PrimeLocalAnalysis
