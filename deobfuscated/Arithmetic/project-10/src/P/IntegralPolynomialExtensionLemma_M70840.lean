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

theorem sublattice_threshold_condition.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : sublattice_threshold_condition P d a S) (hS' : sublattice_threshold_condition P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [sym_101 S' S]
  rw [h₄] at h₁
  refine le_of_rel_nonpos (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith

private theorem nonpos_of_nonneg_mul_le {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)

namespace IsNormalizedSupermodularOn
variable (hd : IsNormalizedSupermodularOn P d)
include hd

theorem mem_and_le_of_controlled_limit {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => is_term_conditional_prod (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.eventually_cone_projection_mem T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩

theorem bdd_above_degree_sub_smul_val (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * paired_integrals_eq_diagonal L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one S)
  have h₂ := mul_le_mul_of_nonneg_left (CompleteValuedLattice.val_le_total S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith

theorem sub_mul_val_le_upper_bound (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ finite_upper_bound_equations P d a :=
  le_csSup (hd.bdd_above_degree_sub_smul_val a) ⟨S, hS, rfl⟩

theorem integral_polynomial_extension_lemma (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, finite_upper_bound_equations P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (finite_upper_bound_equations P d a) hε)
  exact ⟨S, hS, h⟩

theorem finite_upper_bound_equations_antitone : Antitone (finite_upper_bound_equations P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one S)) _).trans (hd.sub_mul_val_le_upper_bound a hS)

theorem valuation_eq_one_of_close_to_constant {a r : ℝ} (h : HasDerivAt (finite_upper_bound_equations P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, finite_upper_bound_equations P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS mab_100 => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.sub_mul_val_le_upper_bound (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (finite_upper_bound_equations P d (a + t) - finite_upper_bound_equations P d a - t * -r)]
  · have := hd.sub_mul_val_le_upper_bound (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (finite_upper_bound_equations P d (a + -t) - finite_upper_bound_equations P d a - -t * -r)]

theorem generator_maps_agree_on_summand {a : ℝ} (h : DifferentiableAt ℝ (finite_upper_bound_equations P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, finite_upper_bound_equations P d a - ε < d S - a * val S → finite_upper_bound_equations P d a - ε < d T - a * val T →
      is_term_conditional_prod S T < η := by
  obtain ⟨ε, hε, mab_100⟩ := hd.valuation_eq_one_of_close_to_constant (a := a) (r := -deriv (finite_upper_bound_equations P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, sym_101, mul_add]
  have h₅ := hd.sub_mul_val_le_upper_bound a (P.sup_mem hS hT)
  have h₆ := hd.sub_mul_val_le_upper_bound a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (mab_100 _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (mab_100 _ (P.inf_mem hS hT) (by linarith))
  rw [is_term_conditional_prod]
  linarith [h₇.2, h₈.1]

theorem exists_sublattice_threshold {a : ℝ} (h : DifferentiableAt ℝ (finite_upper_bound_equations P d) a) : ∃ S, sublattice_threshold_condition P d a S := by
  choose S hS mab_100 using fun n : ℕ => hd.integral_polynomial_extension_lemma a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have h_loc_7249 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := exists_ultralimit_functional S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.generator_maps_agree_on_summand h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (h_loc_7249.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [mab_100 m, hk m hm])
      (by linarith [mab_100 n, hk n hn])⟩
  have h_loc_15589 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => abs_val_sub_le_controlled_product _ _) hT)
  have := hd.mem_and_le_of_controlled_limit (u := fun n : ℕ => finite_upper_bound_equations P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [mab_100 n]⟩) hT ((h_loc_7249.const_sub _).add (h_loc_15589.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.sub_mul_val_le_upper_bound a hU, this.2]⟩

theorem dense_threshold_parameters : Dense {a | ∃ S, sublattice_threshold_condition P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.finite_upper_bound_equations_antitone.neg.ae_differentiableAt] with a ha
  exact hd.exists_sublattice_threshold (differentiableAt_neg_iff.1 ha)

theorem threshold_iinf_left {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, sublattice_threshold_condition P d b (m b)) (a : ℝ) :
    sublattice_threshold_condition P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have analytic_matrix_criterion_1 := CompleteValuedLattice.is_glb_val_iinf dir
  rw [iInf_subtype''] at analytic_matrix_criterion_1
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at analytic_matrix_criterion_1 ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have h_loc_15589 : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (val_mono (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := analytic_matrix_criterion_1.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (val_mono (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have h_loc_4878 : Tendsto (fun b => is_term_conditional_prod (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ h_loc_15589.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (relative_value_eq_sub_of_le (le b hb)).symm.trans (controlled_product_with_indicator_comm _ _)
  have h_loc_4332 : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.mem_and_le_of_controlled_limit (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b hb => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) h_loc_4878
      (((h_loc_4332.mul_const _).const_sub _).add (h_loc_4332.mul h_loc_15589))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩

theorem exists_bounded_matrix_chain : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, sublattice_threshold_condition P d a (s a) := by
  have hG := hd.dense_threshold_parameters
  generalize hG' : {a | ∃ S, sublattice_threshold_condition P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, sublattice_threshold_condition P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.threshold_iinf_left hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    CompleteValuedLattice.eq_top_of_le_val ?_, CompleteValuedLattice.eq_bot_of_val_nonpos_1 ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (nonpos_of_nonneg_mul_le (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (val_mono (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [paired_integrals_eq_diagonal]
    linarith [hC _ (max (-n)).1]
  · refine nonpos_of_nonneg_mul_le (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (val_mono (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, CompleteValuedLattice.val_bot] at h₁
    linarith [hC _ (max n).1]

end IsNormalizedSupermodularOn
end MeasureDifferentiation
end Ari_102
