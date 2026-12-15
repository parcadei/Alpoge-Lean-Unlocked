import P.ResidueMeasureCondition_M94441
import P.EntropyLeOfObservable_M67268

open MeasureTheory
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

theorem residue_finiteness : residue_integral_condition := by
  intro σ _ _ q _ Z E E' p p' hE hle_121 hpp α
  have h1 : PrimeLocalAnalysis.Loc (E α) := PrimeLocalAnalysis.Loc.comp hE.1.1 (fun v => v α)
  have h2 : PrimeLocalAnalysis.Loc (E' α) := PrimeLocalAnalysis.Loc.comp hle_121.1.1 (fun v => v α)
  have hloc : PrimeLocalAnalysis.Loc (fun ω => E α ω - E' α ω) := (h1.exi_114 h2).comp (fun x => x.1 - x.2)
  have exists_uniform_approximation_exponent := PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log hloc 0
  rw [ZMod.card] at exists_uniform_approximation_exponent
  set r := PrimeLocalAnalysis.thi_100 (fun ω => E α ω - E' α ω ≠ 0) with h_arg_1849
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ PrimeLocalAnalysis.IntegralFieldRealization.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ PrimeLocalAnalysis.thi_100 (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          PrimeLocalAnalysis.thi_100 (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hle_121.2
  have h_loc_10850 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have exh_100 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr exh_100
  linarith

end w_arith.E.RelationTerm
