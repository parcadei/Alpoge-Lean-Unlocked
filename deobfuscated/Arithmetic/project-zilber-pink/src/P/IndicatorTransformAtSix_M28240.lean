module

public import P.ExistsBoundedAnnihilatorOfAeval_M11961

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (uniformization_projective_transform)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ}

theorem zmod_cast_ne_of_lt_seven (h : HomogeneousEliminationData p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.meromorphic_data)
    (hb.trans_le h.meromorphic_data))

private theorem common_zero_iff_of_span_eq (h : HomogeneousEliminationData p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  zmod_cast_ne_of_lt_seven h ha hb hab

theorem card_residue_set_eq_three (h : HomogeneousEliminationData p η l) : (projective_residues p).card = 3 := by
  rw [projective_residues, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast common_zero_iff_of_span_eq h (a := 0) (b := 2),
    by exact_mod_cast common_zero_iff_of_span_eq h (a := 0) (b := 3), by exact_mod_cast common_zero_iff_of_span_eq h (a := 2) (b := 3), rfl⟩

theorem six_not_mem_projective_residues (h : HomogeneousEliminationData p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ projective_residues p := by
  simp only [projective_residues, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, h_le_2389⟩ <;> subst hx <;> have := OnePoint.coe_injective h_le_2389
  · exact (common_zero_iff_of_span_eq h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (common_zero_iff_of_span_eq h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (common_zero_iff_of_span_eq h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem four_ne_zero_1 (h : HomogeneousEliminationData p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast common_zero_iff_of_span_eq h (a := 4) (b := 0)

theorem linear_independent_single_pair {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : finite_coordinate_space p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def prime_power_modulus_comparison (p : ℕ) (l : ℝ) : ℝ≥0 := ((projective_residues p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem specialization_degree_coe (h : HomogeneousEliminationData p η l) : (exists_aeval_compatible_specialization η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.exists_quartic_decomposition]) (by linarith [h.eta_lt_quarter]))

omit [Fact p.Prime] in
theorem transport_scale_eq (h : HomogeneousEliminationData p η l) : (RationalSymplecticTransport η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.exists_quartic_decomposition]) (by linarith [h.eta_pos]))

theorem unique_index_of_valuation_lt_one (h : HomogeneousEliminationData p η l) : prime_power_modulus_comparison p l = RationalSymplecticTransport η l + exists_aeval_compatible_specialization η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, specialization_degree_coe h, transport_scale_eq h, prime_power_modulus_comparison, card_residue_set_eq_three h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.exists_quartic_decomposition])]
  ring

structure FundamentalIntervalBounds (p : ℕ) [Fact p.Prime] (η l : ℝ) (h_arg_3299 h_arg_7021 : ℝ → ℝ≥0) : Prop where
  hp : measurable_bounded_on_fundamental_interval p h_arg_3299
  hm : measurable_bounded_on_fundamental_interval p h_arg_7021
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_arg_7021 μ ≤ exists_aeval_compatible_specialization η l ∧ h_arg_3299 μ - exists_aeval_compatible_specialization η l = exists_bounded_degree_map η l μ
  has_100 : ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (B : NormalizedActionData p M) (d d' : finite_coordinate_space p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      real_place_factor p (projective_residues p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projective_linear_combination_1 p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator h_arg_3299) (projective_linear_combination_1 p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator h_arg_7021) (projective_linear_combination_1 p d d' (2 : ZMod p))

theorem exists_fundamental_interval_bounds (h : HomogeneousEliminationData p η l) : ∃ h_arg_3299 h_arg_7021, FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021 := by
  obtain ⟨h_arg_3299, h_arg_7021, hp, hm, wed_100, hc⟩ := bounded_degree_map_decomposition h
  exact ⟨h_arg_3299, h_arg_7021, hp, hm, fun μ hμ => ⟨(wed_100 μ hμ).1, (wed_100 μ hμ).2.1⟩, hc⟩

theorem indicator_mul_window (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * window_indicator η l = (S ∩ exists_group_factorization η l).indicator γ ∧
      S.indicator γ * (1 - window_indicator η l) = (S \ exists_group_factorization η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ exists_group_factorization η l <;>
    simp [window_indicator, hS, hW]

variable {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} {S : Set ℝ}

private theorem degree_map_zero_off_support (h : HomogeneousEliminationData p η l) {μ : ℝ} (hw : μ ∉ exists_group_factorization η l) : exists_bounded_degree_map η l μ = 0 := by
  by_contra ne
  exact hw ((h.degree_bound_le_smul_window μ).2.1 (pos_iff_ne_zero.2 ne))

theorem FundamentalIntervalBounds.localized_indicator_weight_sub_eq (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (h : HomogeneousEliminationData p η l) (hA : exists_group_factorization η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    localized_weight_1 η l j (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) i μ - exists_aeval_compatible_specialization η l =
        localized_weight_1 η l j (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) i μ ∧
      localized_weight_1 η l j (prime_power_modulus_comparison p l) (S.indicator h_arg_7021) i μ - exists_aeval_compatible_specialization η l =
        localized_weight_1 η l j (RationalSymplecticTransport η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : prime_power_modulus_comparison p l - exists_aeval_compatible_specialization η l = RationalSymplecticTransport η l := by rw [unique_index_of_valuation_lt_one h, add_tsub_cancel_right]
  simp only [localized_weight_1, Pi.add_apply]
  by_cases hw : μ ∈ exists_group_factorization η l
  · have hS : μ ∈ S := hA hw
    have hm0 : h_arg_7021 μ - exists_aeval_compatible_specialization η l = 0 := tsub_eq_zero_of_le hm
    have o : window_indicator η l μ = 1 := by simp [window_indicator, hw]
    split_ifs <;> simp_all <;> omega
  · have zero_free_polydisc_iff_ring_bifiltration := degree_map_zero_off_support h hw
    have gp : h_arg_3299 μ ≤ exists_aeval_compatible_specialization η l := by rw [← tsub_eq_zero_iff_le, hp, zero_free_polydisc_iff_ring_bifiltration]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ exists_aeval_compatible_specialization η l → S.indicator γ μ - exists_aeval_compatible_specialization η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : window_indicator η l μ = 0 := by simp [window_indicator, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, zero_free_polydisc_iff_ring_bifiltration]

theorem FundamentalIntervalBounds.fundamental_interval_upper_bound (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (h : HomogeneousEliminationData p η l)
    (hA : exists_group_factorization η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h_arg_3299 μ * exists_bounded_degree_map η l μ : ℝ) = exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ + exists_aeval_compatible_specialization η l * exists_bounded_degree_map η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ exists_group_factorization η l
  · have pos : 0 < exists_bounded_degree_map η l μ := (h.degree_bound_le_smul_window μ).2.2 hw
    have e : h_arg_3299 μ = exists_bounded_degree_map η l μ + exists_aeval_compatible_specialization η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [degree_map_zero_off_support h hw]

private theorem measurable_bounded_ite_zero {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (c : Prop) [Decidable c] :
    measurable_bounded_on_fundamental_interval p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, measurable_bounded_on_fundamental_interval.const 0]

variable [W.IsDense] (D : CommonMeasureFamily W)

omit [W.IsDense] in
private theorem common_measure_projective_identity (D : CommonMeasureFamily W) {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) :
    ∃ g : residue_coordinate_space, ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v, D.indicator_transform_at_six γ (projective_linear_combination e e' v) =
      g • (D.B (.refl ℕ)).F γ (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : siegel_uniformization_1 (exi_114 (exists_geometric_bound_of_generators p 0) (exists_geometric_bound_of_generators p 1)) :=
    (uniformization_row_sum (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (uniform_fibers_of_equiv (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : gram_form_eq_quadratic_of_sum p (.refl ℕ) (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      projective_linear_combination (exists_geometric_bound_of_generators p 0) (exists_geometric_bound_of_generators p 1) v := by
    cases v with
    | infty => exact gram_single_eq _ 1
    | coe s =>
      simp only [projective_linear_combination_1, projective_linear_combination, form_add_period, gram_form_smul, gram_single_eq, ZMod.natCast_zmod_val]; rfl
  have ne : projective_linear_combination_1 p (Finsupp.single 0 1 : finite_coordinate_space p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [projective_linear_combination_1]
    | coe s => exact fun h => by simpa [projective_linear_combination_1] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (uniform_pair_iff.1 (uniformization_projective_transform hc v).1).1]
  cases v <;> rfl

private theorem projective_combination_coe_1 {e e' : characteristic_locus → ZMod p} (c : ZMod p) :
    projective_linear_combination e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [projective_linear_combination]

theorem FundamentalIntervalBounds.indicator_transform_at_six (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (hS : MeasurableSet S)
    {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) :
    real_place_factor p (projective_residues p) (fun v => D.indicator_transform_at_six (S.indicator fun _ => l.toNNReal) (projective_linear_combination e e' v))
        (6 : ZMod p) =
      D.indicator_transform_at_six (S.indicator h_arg_3299) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.indicator_transform_at_six (S.indicator h_arg_7021) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : measurable_bounded_on_fundamental_interval p (S.indicator fun _ => l.toNNReal) := (measurable_bounded_on_fundamental_interval.const _).ind_100 hS
  obtain ⟨g, hg⟩ := common_measure_projective_identity D he
  have key := hb.has_100 W.M (D.B (.refl ℕ)) _ _
    (linear_independent_single_pair (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← smul_real_place_factor, key, smul_box_add,
    ← hg _ (hb.hp.ind_100 hS), ← hg _ (hb.hm.ind_100 hS), projective_combination_coe_1, projective_combination_coe_1]

theorem FundamentalIntervalBounds.inp_100 (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (h : HomogeneousEliminationData p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 X Y)) :
    c • residue_pair_measure D η l j X Y ⊞₂
        projective_average_term D η l j (S.indicator fun _ => l.toNNReal) (projective_residues p) X Y (6 : ZMod p) =
      coefficient_bound_of_algebraic_independence D η l j c (S.indicator h_arg_3299) (exi_101 1 6 X Y) ⊞₂ coefficient_bound_of_algebraic_independence D η l j c (S.indicator h_arg_7021) (exi_101 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  have scale_eq : siegel_uniformization_1 (exi_114 (exi_101 1 2 X Y) Y) := uniformization_affine_change one_ne_zero 2 hE
  have eA : exi_101 1 6 X Y = exi_101 4 1 Y (exi_101 1 2 X Y) := funext fun ω => by
    simp only [exi_101, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : siegel_uniformization_1 (exi_114 (exi_101 1 6 X Y) (exi_101 1 2 X Y)) := eA ▸ uniformization_affine_change (four_ne_zero_1 h) 1 (finite_group_coordinate_comparison scale_eq)
  obtain ⟨hA, hB, -⟩ := uniform_pair_iff.1 hAB
  have cartier_operator_reindex : measurable_bounded_on_fundamental_interval p (1 - window_indicator η l) := (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
  set lo := fun i => if i < j then c • window_indicator η l else 0 with hlo
  have low : ∀ i, measurable_bounded_on_fundamental_interval p (lo i) := fun i => measurable_bounded_ite_zero ((window_indicator_measurable_bounded_1 η l).smul c) _
  have h_lt_752 : ∀ i, measurable_bounded_on_fundamental_interval p (if i < j then window_indicator η l else 0) := fun i =>
    measurable_bounded_ite_zero (window_indicator_measurable_bounded_1 η l) _
  have h_loc_6232 : c • residue_pair_measure D η l j X Y =
      residue_profile_mem D (j + 1) lo (exi_101 1 6 X Y) ⊞₂ residue_profile_mem D (j + 1) lo (exi_101 1 2 X Y) := by
    rw [residue_pair_measure, witt_lift_comparison, residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) hX,
      residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) hY, smul_metric_cone_box,
      ← (residue_profile_add_smul (D := D) h_lt_752 h_lt_752 c hX).2.1, ← (residue_profile_add_smul (D := D) h_lt_752 h_lt_752 c hY).2.1]
    have e : (c • fun i => if i < j then window_indicator η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, residue_profile_add_2 D low low (fun _ _ _ => le_rfl) (finite_group_coordinate_comparison scale_eq) (four_ne_zero_1 h) 1,
      binary_sum_comm (residue_profile_mem D (j + 1) lo Y),
      residue_profile_add_2 D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, measurable_bounded_on_fundamental_interval p γ → ∀ i, measurable_bounded_on_fundamental_interval p (if i = 0 then γ * (1 - window_indicator η l) else 0) :=
    fun hγ _ => measurable_bounded_ite_zero (hγ.mul cartier_operator_reindex) _
  have twisted_power_sum_condition : ∀ {γ}, measurable_bounded_on_fundamental_interval p γ → ∀ i, measurable_bounded_on_fundamental_interval p (if i = j then γ * window_indicator η l else 0) :=
    fun hγ _ => measurable_bounded_ite_zero (hγ.mul (window_indicator_measurable_bounded_1 η l)) _
  have e : ∀ γ, localized_weight_1 η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - window_indicator η l) else 0) +
      fun i => if i = j then γ * window_indicator η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.ind_100 hS
  have hm := hb.hm.ind_100 hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (admissible_ray_of_local_bounds p i ∘ X) ω + c' * (admissible_ray_of_local_bounds p i ∘ Y) ω) = admissible_ray_of_local_bounds p i ∘ exi_101 1 c' X Y :=
    fun c' i hi => (digit_comp_linear_combination 1 c' X Y hi).symm
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, e, e, (residue_profile_add_1 D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (twisted_power_sum_condition hp i))
      (fun i => (q0 hm i).add (twisted_power_sum_condition hm i)) hAB).1, (residue_profile_add_1 D (q0 hp) (q0 hm) (twisted_power_sum_condition hp) (twisted_power_sum_condition hm) hAB).1,
    residue_profile_single D j.succ_pos _ hA, residue_profile_single D j.succ_pos _ hB,
    residue_profile_single D j.lt_succ_self _ hA, residue_profile_single D j.lt_succ_self _ hB, h_loc_6232, projective_average_term,
    (indicator_mul_window S _).1, (indicator_mul_window S _).2,
    hb.indicator_transform_at_six D (S := S \ exists_group_factorization η l) (hS.diff measurableSet_Ioo) (uniformization_reduce hE j.succ_pos),
    hb.indicator_transform_at_six D (S := S ∩ exists_group_factorization η l) (hS.inter measurableSet_Ioo) (uniformization_reduce hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (indicator_mul_window S h_arg_3299).1, (indicator_mul_window S h_arg_3299).2, (indicator_mul_window S h_arg_7021).1,
    (indicator_mul_window S h_arg_7021).2]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
