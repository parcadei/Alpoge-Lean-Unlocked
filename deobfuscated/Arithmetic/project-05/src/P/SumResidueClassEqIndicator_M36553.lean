module
public import P.BoundedAdjointLatticeOfIntertwining_M47958
import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates

namespace mangoldt_progression_series_lower_bound

open ArithmeticFunction ArithmeticFunction.vonMangoldt

theorem sum_residue_class_eq_indicator (q : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, a < q) (n : ℕ) :
    ∑ a ∈ S, residueClass (a : ZMod q) n = if n % q ∈ S then vonMangoldt n else 0 := by
  have key : ∀ a ∈ S, residueClass (a : ZMod q) n = if n % q = a then vonMangoldt n else 0 := by
    intro a ha
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (hS a ha)]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]

end mangoldt_progression_series_lower_bound

open ArithmeticFunction ArithmeticFunction.vonMangoldt mangoldt_progression_series_lower_bound in
theorem mangoldt_progression_series_lower_bound_1 : mangoldt_progression_series_lower_bound := by
  intro q S hq hS
  have : NeZero q := ⟨by omega⟩
  have hex : ∀ a ∈ S, ∃ C : ℝ, ∀ {x : ℝ} (_ : x ∈ Set.Ioc 1 2),
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, residueClass (a : ZMod q) n / (n : ℝ) ^ x :=
    fun a ha => LSeries_residueClass_lower_bound ((ZMod.isUnit_iff_coprime a q).mpr (hS a ha).2)
  choose! ChainMatrixConditions hCf using hex
  refine ⟨∑ a ∈ S, ChainMatrixConditions a, fun x hx1 hx2 => ?_⟩
  have hsum : ∀ a ∈ S, Summable fun n : ℕ => residueClass (a : ZMod q) n / (n : ℝ) ^ x := fun a _ =>
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one _).trans_lt <| mod_cast hx1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ n : ℕ, ∑ a ∈ S, residueClass (a : ZMod q) n / (n : ℝ) ^ x =
      (if n % q ∈ S then vonMangoldt n else 0) / (n : ℝ) ^ x := fun n => by
    rw [← Finset.sum_div, sum_residue_class_eq_indicator q S (fun a ha => (hS a ha).1) n]
  have hei_109 : ∑ a ∈ S, ((q.totient : ℝ)⁻¹ / (x - 1) - ChainMatrixConditions a) ≤
      ∑ a ∈ S, ∑' n, residueClass (a : ZMod q) n / (n : ℝ) ^ x :=
    Finset.sum_le_sum fun a ha => hCf a ha ⟨hx1, hx2⟩
  rw [← Summable.tsum_finsetSum hsum] at hei_109
  simp only [exists_ad_nilpotent_eigenvector_of_row_pairings, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hei_109
  calc ((S.card : ℝ) / q.totient) / (x - 1) - ∑ a ∈ S, ChainMatrixConditions a
      = (S.card : ℝ) * ((q.totient : ℝ)⁻¹ / (x - 1)) - ∑ a ∈ S, ChainMatrixConditions a := by ring
    _ ≤ _ := hei_109

end w_arith.FinitePolynomialEstimates
