module

public import P.ExistsBoundedAnnihilatorOfAeval_M42762

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ}

theorem zmod_cast_ne_of_lt_seven (h : HomogeneousEliminationData p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.meromorphic_data), ZMod.val_cast_of_lt (hb.trans_le h.meromorphic_data)] at this
  exact hab this
theorem card_residue_set_eq_three (h : HomogeneousEliminationData p η l) : (projective_residues p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [projective_residues, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem six_not_mem_projective_residues (h : HomogeneousEliminationData p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ projective_residues p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [projective_residues, h₁, h₂, h₃]
theorem four_ne_zero_1 (h : HomogeneousEliminationData p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast zmod_cast_ne_of_lt_seven h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem linear_independent_single_pair {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : finite_coordinate_space p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def prime_power_modulus_comparison (p : ℕ) (l : ℝ) : ℝ≥0 := ((projective_residues p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem specialization_degree_coe (h : HomogeneousEliminationData p η l) : (exists_aeval_compatible_specialization η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_lt_quarter]))
omit [Fact p.Prime] in
theorem transport_scale_eq (h : HomogeneousEliminationData p η l) : (RationalSymplecticTransport η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_pos]))
theorem unique_index_of_valuation_lt_one (h : HomogeneousEliminationData p η l) : prime_power_modulus_comparison p l = RationalSymplecticTransport η l + exists_aeval_compatible_specialization η l := by
  refine NNReal.eq ?_
  rw [prime_power_modulus_comparison, card_residue_set_eq_three h, NNReal.coe_add, specialization_degree_coe h, transport_scale_eq h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.exists_square_decomposition_of_quartic])]
  push_cast
  ring

structure FundamentalIntervalBounds (p : ℕ) [Fact p.Prime] (η l : ℝ) (h_arg_3299 h_arg_7021 : ℝ → ℝ≥0) : Prop where
  hp : measurable_bounded_on_fundamental_interval p h_arg_3299
  hm : measurable_bounded_on_fundamental_interval p h_arg_7021
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_arg_7021 μ ≤ exists_aeval_compatible_specialization η l ∧ h_arg_3299 μ - exists_aeval_compatible_specialization η l = exists_bounded_degree_map η l μ
  has_100 : ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (B : NormalizedActionData p M) (d d' : finite_coordinate_space p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      real_place_factor p (projective_residues p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projective_linear_combination_1 p d d' v)) (6 : ZMod p) =
        B.F (S.indicator h_arg_3299) (projective_linear_combination_1 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_arg_7021) (projective_linear_combination_1 p d d' (2 : ZMod p))
theorem exists_fundamental_interval_bounds (h : HomogeneousEliminationData p η l) : ∃ h_arg_3299 h_arg_7021, FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021 :=
  let ⟨h_arg_3299, h_arg_7021, hp, hm, val, has_100⟩ := bounded_degree_map_decomposition h
  ⟨h_arg_3299, h_arg_7021, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, has_100⟩

theorem indicator_mul_window (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * window_indicator η l = (S ∩ exists_group_factorization η l).indicator γ ∧
      S.indicator γ * (1 - window_indicator η l) = (S \ exists_group_factorization η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h₁, h₂]

variable {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} {S : Set ℝ}
theorem FundamentalIntervalBounds.localized_indicator_weight_sub_eq (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (h : HomogeneousEliminationData p η l) (hA : exists_group_factorization η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    localized_weight_1 η l j (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) i μ - exists_aeval_compatible_specialization η l = localized_weight_1 η l j (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) i μ ∧
      localized_weight_1 η l j (prime_power_modulus_comparison p l) (S.indicator h_arg_7021) i μ - exists_aeval_compatible_specialization η l = localized_weight_1 η l j (RationalSymplecticTransport η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [unique_index_of_valuation_lt_one h]
  by_cases hw : μ ∈ exists_group_factorization η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [localized_weight_1, window_indicator, ite_apply, hw, hA hw, v₂, v₃]
    · simp [localized_weight_1, window_indicator, ite_apply, hw, lt, lt.ne]
  · have z : exists_bounded_degree_map η l μ = 0 := by simpa [hw] using (h.degree_bound_le_smul_window μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [localized_weight_1, window_indicator, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem FundamentalIntervalBounds.fundamental_interval_upper_bound (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (h : HomogeneousEliminationData p η l) (hA : exists_group_factorization η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator h_arg_3299 μ * exists_bounded_degree_map η l μ : ℝ) = exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ + exists_aeval_compatible_specialization η l * exists_bounded_degree_map η l μ := by
  rcases (zero_le (a := exists_bounded_degree_map η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : exists_aeval_compatible_specialization η l ≤ h_arg_3299 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.degree_bound_le_smul_window μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : CommonMeasureFamily W)
theorem FundamentalIntervalBounds.indicator_transform_at_six (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (hS : MeasurableSet S) {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) :
    real_place_factor p (projective_residues p) (fun v => D.indicator_transform_at_six (S.indicator fun _ => l.toNNReal) (projective_linear_combination e e' v)) (6 : ZMod p) =
      D.indicator_transform_at_six (S.indicator h_arg_3299) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.indicator_transform_at_six (S.indicator h_arg_7021) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := exists_independent_subset_rank_bound Unit (siegel_uniformization_pair he).1
  obtain ⟨B, hB, -⟩ := (siegel_uniformization_pair he).periodic_relation_of_coefficients i.symm
  obtain ⟨B', -, link, -⟩ := D.lattice_atlas_interval_bound (siegel_uniformization_pair he) hB
  have line : ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v,
      B'.F γ (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.indicator_transform_at_six γ (projective_linear_combination e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [projective_linear_combination]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [projective_linear_combination]
  have := hb.has_100 _ B' _ _ (linear_independent_single_pair zero_ne_one) S hS
  simp only [line _ ((measurable_bounded_on_fundamental_interval.const _).ind_100 hS), line _ (hb.hp.ind_100 hS), line _ (hb.hm.ind_100 hS)] at this
  simpa [projective_linear_combination] using this

theorem FundamentalIntervalBounds.inp_100 (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (h : HomogeneousEliminationData p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 X Y)) :
    c • residue_pair_measure D η l j X Y ⊞₂ projective_average_term D η l j (S.indicator fun _ => l.toNNReal) (projective_residues p) X Y (6 : ZMod p) =
      coefficient_bound_of_algebraic_independence D η l j c (S.indicator h_arg_3299) (exi_101 1 6 X Y) ⊞₂ coefficient_bound_of_algebraic_independence D η l j c (S.indicator h_arg_7021) (exi_101 1 2 X Y) := by
  have hw : MeasurableSet (exists_group_factorization η l) := measurableSet_Ioo
  have eval_det_mul_det_mem := uniformization_affine_change one_ne_zero 6 hE
  have e : exi_101 (-4) 1 Y (exi_101 1 6 X Y) = exi_101 1 2 X Y := funext fun ω => by
    simp only [exi_101, Equiv.apply_symm_apply]
    congr 1
    module
  have h_loc_8035 := uniformization_affine_change (neg_ne_zero.2 (four_ne_zero_1 h)) 1 (finite_group_coordinate_comparison eval_det_mul_det_mem)
  rw [e] at h_loc_8035
  have h_loc_23199 := finite_group_coordinate_comparison h_loc_8035
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 h_loc_23199
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then window_indicator η l else 0
  have hω : ∀ i, measurable_bounded_on_fundamental_interval p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [window_indicator_measurable_bounded_1 η l, measurable_bounded_on_fundamental_interval.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p a → ∀ i, measurable_bounded_on_fundamental_interval p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, measurable_bounded_on_fundamental_interval.const 0]
  have frame_vanishing_and_independence : ∀ a : ℝ → ℝ≥0, localized_weight_1 η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - window_indicator η l) else 0) + fun i => if i = j then a * window_indicator η l else 0) := fun a => by
    funext i
    rw [localized_weight_1, add_assoc]
    simp [ω]
  have V : residue_pair_measure D η l j X Y = residue_profile_mem D (j + 1) ω (exi_101 1 6 X Y) ⊞₂ residue_profile_mem D (j + 1) ω (exi_101 1 2 X Y) := by
    rw [residue_pair_measure, witt_lift_comparison, residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) (uniform_pair_iff.1 hE).1,
      residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) (uniform_pair_iff.1 hE).2.1,
      ← residue_profile_add_2 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, binary_sum_comm, binary_sum_comm (residue_profile_mem D _ ω (exi_101 1 6 X Y)),
      ← e, residue_profile_add_2 D hω hω (fun _ _ _ => le_rfl) (finite_group_coordinate_comparison eval_det_mul_det_mem) (neg_ne_zero.2 (four_ne_zero_1 h)) 1]
  have p₁ := hb.hp.ind_100 (hS.diff hw)
  have p₂ := hb.hm.ind_100 (hS.diff hw)
  have p₃ := hb.hp.ind_100 (hS.inter hw)
  have p₄ := hb.hm.ind_100 (hS.inter hw)
  have hc : ∀ i, measurable_bounded_on_fundamental_interval p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) → ∀ i, measurable_bounded_on_fundamental_interval p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, frame_vanishing_and_independence, frame_vanishing_and_independence]
  simp only [indicator_mul_window]
  rw [(residue_profile_add_1 D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) h_loc_23199).1,
    (residue_profile_add_1 D (one p₁) (one p₂) (one p₃) (one p₄) h_loc_23199).1,
    (residue_profile_add_smul hω hω c u).2.1, (residue_profile_add_smul hω hω c u').2.1, ← smul_metric_cone_box, ← V,
    residue_profile_single D j.succ_pos _ u, residue_profile_single D j.succ_pos _ u', residue_profile_single D j.lt_succ_self _ u,
    residue_profile_single D j.lt_succ_self _ u', projective_average_term, (indicator_mul_window _ _).1, (indicator_mul_window _ _).2,
    hb.indicator_transform_at_six D (hS.diff hw) (uniformization_reduce hE j.succ_pos), hb.indicator_transform_at_six D (hS.inter hw) (uniformization_reduce hE j.lt_succ_self),
    digit_comp_linear_combination _ _ _ _ j.succ_pos, digit_comp_linear_combination _ _ _ _ j.succ_pos, digit_comp_linear_combination _ _ _ _ j.lt_succ_self, digit_comp_linear_combination _ _ _ _ j.lt_succ_self]
  rfl

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
