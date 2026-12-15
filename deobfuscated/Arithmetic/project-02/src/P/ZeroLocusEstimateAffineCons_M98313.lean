import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace differentiability_continuity_2

theorem zero_locus_estimate_affine_cons {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1))
    (z : Space_1 n) :
    (U.slice a).exists_nearby_value_with_bounded_finset z = U.exists_nearby_value_with_bounded_finset (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, BoundaryClosedFlags.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem tsum_zero_locus_shift {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1))
    (g : X → ℝ≥0∞) (z : Space_1 n) :
    ∑' x : (U.slice a).exists_nearby_value_with_bounded_finset z, g x * ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x)) =
      (∑' x : U.exists_nearby_value_with_bounded_finset (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + exists_bounded_radical_certificate z) := by
  have h1 : ∑' x : (U.slice a).exists_nearby_value_with_bounded_finset z, g x * ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x)) =
      ∑' x : (U.slice a).exists_nearby_value_with_bounded_finset z, g x * ENNReal.ofReal (1 + exists_bounded_radical_certificate z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, zero_locus_estimate_affine_cons, ENNReal.tsum_mul_right]

end differentiability_continuity_2

theorem differentiability_continuity_2 : theta_differentiability_condition := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).exists_nearby_value_with_bounded_finset z,
    g x * ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => differentiability_continuity_2.tsum_zero_locus_shift U a g z) ha

end w_arith.PolynomialLinearAlgebra_1.Count_1
