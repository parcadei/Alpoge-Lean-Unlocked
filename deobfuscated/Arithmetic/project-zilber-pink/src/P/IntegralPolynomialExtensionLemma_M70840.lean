module

public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102
namespace MeasureDifferentiation
open Con_101
variable {L : Type*} [CompleteValuedLattice L]

structure IsNormalizedSupermodularOn (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  eventually_cone_projection_mem : ∀ T c, (∀ ε > 0, ∃ S ∈ P, is_term_conditional_prod S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def sublattice_threshold_condition (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def finite_upper_bound_equations (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem sublattice_threshold_condition.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : sublattice_threshold_condition P d a S) (hS' : sublattice_threshold_condition P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [Con_101.sym_101 S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact Con_101.eq_of_le_of_val_ge inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem nonpos_of_nat_mul_bounded {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace IsNormalizedSupermodularOn
variable (hd : IsNormalizedSupermodularOn P d)
include hd

theorem mem_and_le_of_controlled_limit {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => is_term_conditional_prod (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.eventually_cone_projection_mem T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, h_integrable_63, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, h_integrable_63, h2i.trans_le hi.2⟩

theorem bdd_above_degree_sub_smul_val (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * paired_integrals_eq_diagonal L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one S, CompleteValuedLattice.val_le_total S]

private theorem affine_value_image_nonempty (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem sub_mul_val_le_upper_bound (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ finite_upper_bound_equations P d a :=
  le_csSup (hd.bdd_above_degree_sub_smul_val a) ⟨S, hS, rfl⟩

private theorem upper_bound_le_threshold_value {a : ℝ} {S : L} (hS : sublattice_threshold_condition P d a S) :
    finite_upper_bound_equations P d a ≤ d S - a * val S :=
  csSup_le (affine_value_image_nonempty hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem integral_polynomial_extension_lemma (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, finite_upper_bound_equations P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (affine_value_image_nonempty hd a) (show finite_upper_bound_equations P d a - ε < finite_upper_bound_equations P d a by linarith)
  exact ⟨S, hS, h⟩

theorem finite_upper_bound_equations_antitone : Antitone (finite_upper_bound_equations P d) := fun a b hab ↦
  csSup_le (affine_value_image_nonempty hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.sub_mul_val_le_upper_bound a hS, mul_le_mul_of_nonneg_right hab (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one S)]

theorem valuation_eq_one_of_close_to_constant {a r : ℝ} (h : HasDerivAt (finite_upper_bound_equations P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, finite_upper_bound_equations P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.sub_mul_val_le_upper_bound (a + δ / 2) hS, hd.sub_mul_val_le_upper_bound (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem generator_maps_agree_on_summand {a : ℝ} (h : DifferentiableAt ℝ (finite_upper_bound_equations P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, finite_upper_bound_equations P d a - ε < d S - a * val S →
      finite_upper_bound_equations P d a - ε < d T - a * val T → is_term_conditional_prod S T < η := by
  obtain ⟨ε, hε, wed_100⟩ := hd.valuation_eq_one_of_close_to_constant (a := a) (r := -deriv (finite_upper_bound_equations P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn h_loc_13634 => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, Con_101.sym_101]
  have valuation_eq_one_iff_mem_and_inv := abs_le.1 (wed_100 _ hu (by linarith [hd.sub_mul_val_le_upper_bound a hi, hd.sup S hS T hT]))
  have poly_prime_of_valuation_test := abs_le.1 (wed_100 _ hi (by linarith [hd.sub_mul_val_le_upper_bound a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [valuation_eq_one_iff_mem_and_inv.1, valuation_eq_one_iff_mem_and_inv.2, poly_prime_of_valuation_test.1, poly_prime_of_valuation_test.2]

theorem exists_sublattice_threshold {a : ℝ} (h : DifferentiableAt ℝ (finite_upper_bound_equations P d) a) : ∃ S, sublattice_threshold_condition P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, finite_upper_bound_equations P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.integral_polynomial_extension_lemma a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, is_term_conditional_prod (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, h_loc_19040⟩ := hd.generator_maps_agree_on_summand h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => h_loc_19040 _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := Con_101.exists_ultralimit_functional S hc
  have com_102 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Con_101.abs_val_sub_le_controlled_product (S n) T) hT)
  obtain ⟨h_loc_6248, h_loc_10579⟩ := hd.mem_and_le_of_controlled_limit (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := finite_upper_bound_equations P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (com_102.const_mul a))
  exact ⟨T, h_loc_6248, fun U hU => by linarith [hd.sub_mul_val_le_upper_bound a hU]⟩

theorem dense_threshold_parameters : Dense {a | ∃ S, sublattice_threshold_condition P d a S} := by
  have hmono : Monotone fun a => -finite_upper_bound_equations P d a := fun a b hab => neg_le_neg (hd.finite_upper_bound_equations_antitone hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.exists_sublattice_threshold (by simpa using ha.neg)

theorem threshold_iinf_left {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, sublattice_threshold_condition P d b (m b))
    (a : ℝ) : sublattice_threshold_condition P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have eva_108 : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [sublattice_threshold_condition.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have com_102 := CompleteValuedLattice.tendsto_val_iinf hanti
  have exists_normalized_moment_derivative : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      is_term_conditional_prod (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ com_102.sub_const _).congr
    fun i => by rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (iInf_le _ i)]
  obtain ⟨h_loc_6248, h_loc_10579⟩ := hd.mem_and_le_of_controlled_limit (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [upper_bound_le_threshold_value hd (hm _ i.2.1), hd.finite_upper_bound_equations_antitone (le_of_lt i.2.2)]⟩) exists_normalized_moment_derivative
    ((tendsto_const_nhds (x := finite_upper_bound_equations P d a)).add (hcoe.mul com_102))
  exact ⟨h_loc_6248, fun U hU => by linarith [hd.sub_mul_val_le_upper_bound a hU]⟩

theorem exists_bounded_matrix_chain : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, sublattice_threshold_condition P d a (s a) := by
  have hG := hd.dense_threshold_parameters
  have hex : ∀ b ∈ {a | ∃ S, sublattice_threshold_condition P d a S}, ∃ S, sublattice_threshold_condition P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, sublattice_threshold_condition P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, sublattice_threshold_condition P d a (s a) := fun a => by rw [hs]; exact hd.threshold_iinf_left hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply CompleteValuedLattice.eq_top_of_le_val
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (nonpos_of_nat_mul_bounded (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (Con_101.val_mono (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply CompleteValuedLattice.eq_bot_of_val_nonpos_1
    refine nonpos_of_nat_mul_bounded (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, CompleteValuedLattice.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (Con_101.val_mono (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end IsNormalizedSupermodularOn
end MeasureDifferentiation
end Ari_102
