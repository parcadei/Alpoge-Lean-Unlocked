import P.LatticeProductComparison_M42318

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace SubmoduleVolume

theorem frequently_line_meets_open (n : ℕ) (O : Set (Space_1 (n + 1))) (hO : IsOpen O) (eva_108 : O.Nonempty) :
    ∃ᶠ L in exists_finite_coordinates_of_rel_prime n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := eva_108
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := eva_108
    have hA : IsOpen {a : Space_1 (n + 2) | lattice_product_comparison a (Fin.tail ξ) ∈ O} :=
      hO.preimage (differentiable_lattice_product_1 _).continuous
    have hpos : volume {a : Space_1 (n + 2) | lattice_product_comparison a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, lattice_product_single_tail]⟩).ne'
    intro h
    simp only [exists_finite_coordinates_of_rel_prime, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (lattice_product_comparison a ⁻¹' O) (hO.preimage (differentiable_lattice_product a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, lattice_comparison_add_smul] at hs
    exact hL ⟨s, hs⟩

theorem coordinate_filter_ne_bot (n : ℕ) : (exists_finite_coordinates_of_rel_prime n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((frequently_line_meets_open n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem eventually_last_coordinates_normalized (n : ℕ) : ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [exists_finite_coordinates_of_rel_prime, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end SubmoduleVolume

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
