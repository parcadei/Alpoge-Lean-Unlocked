module
public import P.PolarConeSmulAdd_M19620
public import P.ExistsFieldExtensionOfIntegral_M83562

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem exists_zero_mass_in_open_interval {Λ : Type*} [CompleteValuedLattice Λ] (x : Mri_100 Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.exists_computable_theta_level {c} = 0 := by
  have eva_108 : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae eva_108
    (MeasureTheory.ae_restrict_of_ae (Mri_100.IntegrableFunctions_2.ae_singleton_measure_zero x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def arithmetic_submodule_condition (S : h.W.M.Sub Unit) : Prop := ∀ g : configuration_permutation_subgroup prime_measure_index, (h.W.act.hom g).app Unit S = S

structure FixedSubspaceFamily (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.arithmetic_submodule_condition (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, Fin_101.eta_100 (T ⊓ A j) = Fin_101.eta_100 T
  disjoint_span_image_1 : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.arithmetic_submodule_condition S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem action_top_bot (g : configuration_permutation_subgroup prime_measure_index) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← NormalizedMeasureAction.action_step, NormalizedMeasureAction.eventually_bounded_scaled_displacement]
  have e0 := e 0
  have e1 := e 1
  rw [Mri_100.zero_step, if_pos le_rfl] at e0
  rw [Mri_100.zero_step, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem action_residual_independence (g : configuration_permutation_subgroup prime_measure_index) (S : h.W.M.Sub Unit) :
    g • (Mri_100.algebraic_independent_of_adjoin_eq_top S : h.W.M.F) = Mri_100.algebraic_independent_of_adjoin_eq_top ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.action_top_bot g
  apply Mri_100.ext
  funext a
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step]
  by_cases h0 : a ≤ 0
  · rw [Mri_100.step_eq_top_of_nonpos _ h0, Mri_100.step_eq_top_of_nonpos _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [Mri_100.step_indicator _ (lt_of_not_ge h0) h1, Mri_100.step_indicator _ (lt_of_not_ge h0) h1]
    · rw [Mri_100.step_eq_bot_of_one_lt _ (lt_of_not_ge h1), Mri_100.step_eq_bot_of_one_lt _ (lt_of_not_ge h1), hb]

theorem residual_subspace_admissible (S : h.W.M.Sub Unit) : h.arithmetic_submodule_condition S ↔ admissible_point (Mri_100.algebraic_independent_of_adjoin_eq_top S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.action_residual_independence, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.action_residual_independence g S).symm.trans (hS g))
    simpa only [Mri_100.step_indicator _ one_pos le_rfl] using e

theorem arithmetic_step_of_admissible (p : h.W.M.F) (hp : admissible_point p) (a : ℝ) : h.arithmetic_submodule_condition (p.step a) := fun g => by
  rw [← NormalizedMeasureAction.action_step, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hp g]

theorem arithmetic_submodule_inf {S T : h.W.M.Sub Unit} (hS : h.arithmetic_submodule_condition S) (hT : h.arithmetic_submodule_condition T) :
    h.arithmetic_submodule_condition (S ⊓ T) := fun g => by
  have k : Fin_101.is_measure_preserving (h.W.act.hom g) := h.W.ratio_multiplier_eq g
  have e := k.map_indexed_infimum (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem rank_measure_top_eq_one : Fin_101.eta_100 (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [Fin_101.rank_top_eq_card, h.W.mass, Fintype.card_unit]; norm_num

theorem rank_multiplier_nonneg (S : h.W.M.Sub Unit) : 0 ≤ Fin_101.eta_100 S := by
  have := Fin_101.subspace_measure_strict_mono.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [Fin_101.bottom_weight_eq_zero] at this

theorem rank_measure_pos_of_ne_bot (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < Fin_101.eta_100 S := by
  have := Fin_101.subspace_measure_strict_mono (bot_lt_iff_ne_bot.2 h0)
  rwa [Fin_101.bottom_weight_eq_zero] at this

theorem pairing_le_residual (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) y := by
  rw [Mri_100.step_pairing_eq_integral]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, Fin_101.val_eq_ratio_multiplier]
    exact h.rank_multiplier_nonneg _

theorem inv_card_le_rank_multiplier (S : h.W.M.Sub Unit) (hS : h.arithmetic_submodule_condition S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ Fin_101.eta_100 S := by
  have hp : admissible_point (Mri_100.algebraic_independent_of_adjoin_eq_top S : h.W.M.F) := (h.residual_subspace_admissible S).1 hS
  have e := h.admissible_point_product_bound (Mri_100.algebraic_independent_of_adjoin_eq_top S) hp (Mri_100.algebraic_independent_of_adjoin_eq_top S)
  rw [finsum_eq_sum_of_fintype, Mri_100.residual_total_eq_val, Fin_101.val_eq_ratio_multiplier] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (h.embedding_family_descent σ (Mri_100.algebraic_independent_of_adjoin_eq_top S)) :=
    fun σ _ => h.pairing_le_residual S _ fun a ha => by
      rw [embedding_family_descent, Mri_100.map_filtration_step, Mri_100.step_eq_top_of_nonpos _ ha]; exact h.descent_top σ
  have h1 : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (h.embedding_family_descent 1 (Mri_100.algebraic_independent_of_adjoin_eq_top S)) = Fin_101.eta_100 S := by
    rw [(h.embedding_descent_mul_and_one 1 1 _).2, Mri_100.bilinear_residual_eq_val_inf, inf_idem, Fin_101.val_eq_ratio_multiplier]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.rank_measure_pos_of_ne_bot S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * Fin_101.eta_100 S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem exists_arithmetic_complement (S : h.W.M.Sub Unit) (hS : h.arithmetic_submodule_condition S) :
    ∃ S', h.arithmetic_submodule_condition S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : admissible_point (Mri_100.algebraic_independent_of_adjoin_eq_top S : h.W.M.F) := (h.residual_subspace_admissible S).1 hS
  obtain ⟨p', hp', h_loc_8599, hsum⟩ := h.trace_pairing_lie_criterion _ hp
  obtain ⟨a, ⟨ha0, harnack_imaginary_part⟩, hla⟩ := exists_zero_mass_in_open_interval (Mri_100.algebraic_independent_of_adjoin_eq_top S : h.W.M.F) 0 1 one_pos
  have exists_square_parameter_configuration : (Mri_100.algebraic_independent_of_adjoin_eq_top S : h.W.M.F).step a = S := Mri_100.step_indicator _ ha0 harnack_imaginary_part.le
  refine ⟨p'.step (-a), h.arithmetic_step_of_admissible p' hp' _, ?_, fun T => ?_⟩
  · have hc := h_loc_8599.is_compl_step_of_mass_zero hla
    rw [exists_square_parameter_configuration] at hc
    exact hc.inf_eq_bot
  · have hk : Mri_100.filtration_pair_compatible_1 (Mri_100.algebraic_independent_of_adjoin_eq_top S) p' T := hsum (Mri_100.algebraic_independent_of_adjoin_eq_top T)
    have e := (h_loc_8599.com_101 T).1 hk a hla
    rwa [exists_square_parameter_configuration] at e


def subspace_family_condition_1 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.arithmetic_submodule_condition (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, Fin_101.eta_100 (T ⊓ A j) = Fin_101.eta_100 T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem family_size_le_card {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.subspace_family_condition_1 k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.rank_measure_top_eq_one] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, Fin_101.eta_100 (A j) :=
    Finset.sum_le_sum fun j _ => h.inv_card_le_rank_multiplier _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem exists_family_succ {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.subspace_family_condition_1 k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.arithmetic_submodule_condition S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.subspace_family_condition_1 (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', h_loc_12597, hsplit⟩ := h.exists_arithmetic_complement S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      Fin_101.eta_100 (T ⊓ A j) = Fin_101.eta_100 (T ⊓ (A j ⊓ S)) + Fin_101.eta_100 (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) h_loc_12597.le)
    have m := Fin_101.weight_sup_add_weight_inf (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, Fin_101.bottom_weight_eq_zero, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact h_loc_12597.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.arithmetic_submodule_inf (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.arithmetic_submodule_inf (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, Fin_101.eta_100 (T ⊓ Function.update A j (A j ⊓ S) i) =
        Fin_101.eta_100 (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, Fin_101.eta_100 (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have eva_108 : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' eva_108).le)

theorem exists_fixed_subspace_family : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.FixedSubspaceFamily k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.subspace_family_condition_1 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.action_top_bot g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.rank_measure_top_eq_one
      rw [e0, Fin_101.bottom_weight_eq_zero] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.subspace_family_condition_1 k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.exists_family_succ hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.subspace_family_condition_1 k A)
    (h.family_size_le_card hB) ⟨B, hB⟩
  omega

theorem step_eq_bot_of_vanishing {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedSubspaceFamily k A) (q : h.W.M.F) (hq : admissible_point q)
    (h0 : ∀ j, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have h_loc_14297 : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.arithmetic_step_of_admissible q hq a) j with e | e
    · exact e
    · exfalso
      have h_loc_241 : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.rank_measure_pos_of_ne_bot _ (hA.ne_bot j)
      have hint := Mri_100.integrable_meet_step_sub (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => Fin_101.eta_100 (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => Fin_101.eta_100 (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (h_loc_241.trans (q.anti hb))
          rw [hm]
          by_cases analytic_polynomial_condition_of_special_linear : b ≤ 0
          · rw [if_pos analytic_polynomial_condition_of_special_linear, if_neg (fun hh => absurd hh.1 (not_lt.2 analytic_polynomial_condition_of_special_linear)), sub_self]
          · rw [if_neg analytic_polynomial_condition_of_special_linear, if_pos ⟨lt_of_not_ge analytic_polynomial_condition_of_special_linear, hb⟩, sub_zero, Fin_101.val_eq_ratio_multiplier]
        · have analytic_polynomial_condition_of_special_linear : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg analytic_polynomial_condition_of_special_linear, sub_zero, Fin_101.val_eq_ratio_multiplier]
          exact h.rank_multiplier_nonneg _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← Mri_100.step_pairing_eq_integral, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [h_loc_14297, Fin_101.bottom_weight_eq_zero, Finset.sum_const_zero] at e
  by_contra eva_108
  exact (h.rank_measure_pos_of_ne_bot _ eva_108).ne e

theorem eq_zero_of_pairings_zero {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedSubspaceFamily k A) (p : h.W.M.F) (hp : admissible_point p)
    (h0 : ∀ j, matrix_family_bilinear_form p (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', h_loc_8599, hsum⟩ := h.trace_pairing_lie_criterion p hp
  have h_loc_23187 : ∀ j, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) p = 0 := fun j => by rw [matrix_family_pairing_comm]; exact h0 j
  have h1 : ∀ j, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) p' = 0 := fun j => by linarith [hsum (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)), h_loc_23187 j]
  have hpos := h.step_eq_bot_of_vanishing hA p hp h_loc_23187
  have h_lt_1150 := h.step_eq_bot_of_vanishing hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := exists_zero_mass_in_open_interval p a 0 ha
    have hc := h_loc_8599.is_compl_step_of_mass_zero hlc
    rw [h_lt_1150 (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply Mri_100.ext
  funext a
  rw [Mri_100.zero_step]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem bilinear_form_add_residual {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedSubspaceFamily k A) (x y : h.W.M.F) :
    (mem_polar_cone_1 x ↔ ∀ j, matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) = 0) ∧
      (∀ j, matrix_family_bilinear_form (x ⊞₂ y) (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) = matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) + matrix_family_bilinear_form y (Mri_100.algebraic_independent_of_adjoin_eq_top (A j))) ∧
      ∀ j, |matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A j))| ≤ isi_100 (exi_148 x) := by
  have hfix : ∀ j, admissible_point (Mri_100.algebraic_independent_of_adjoin_eq_top (A j) : h.W.M.F) := fun j => (h.residual_subspace_admissible _).1 (hA.fixed j)
  have hpr : admissible_point (exi_148 x) := (h.kernel_projector_properties x x 0 1).1
  refine ⟨⟨fun hx j => (h.mem_polar_cone_iff_pairing_eq_zero x).1 hx _ (hfix j), fun hx => (h.mem_polar_cone_iff_pairing_eq_zero x).2 fun p hp => ?_⟩,
    fun j => (h.admissible_translation_isometry _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : exi_148 x = 0 := h.eq_zero_of_pairings_zero hA (exi_148 x) hpr fun j => by
      rw [← h.bilinear_form_projector x _ (hfix j)]; exact hx j
    rw [h.bilinear_form_projector x p hp, hz, matrix_family_pairing_comm, bilinear_form_zero_right]
  · rw [h.bilinear_form_projector x _ (hfix j)]
    have hn : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (A j) : h.W.M.F) ≤ 1 := by
      have e : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← pairing_self_eq_norm_sq, Mri_100.bilinear_residual_eq_val_inf, inf_idem, Fin_101.val_eq_ratio_multiplier, ← h.rank_measure_top_eq_one]
        exact Fin_101.subspace_measure_strict_mono.monotone le_top
      nlinarith [matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top (A j) : h.W.M.F)]
    calc |matrix_family_bilinear_form (exi_148 x) (Mri_100.algebraic_independent_of_adjoin_eq_top (A j))| ≤ isi_100 (exi_148 x) * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (A j) : h.W.M.F) := abs_bilinear_form_le_1 _ _
      _ ≤ isi_100 (exi_148 x) * 1 := mul_le_mul_of_nonneg_left hn (matrix_norm_nonneg _)
      _ = isi_100 (exi_148 x) := mul_one _

end Ext

end com_125.Field
