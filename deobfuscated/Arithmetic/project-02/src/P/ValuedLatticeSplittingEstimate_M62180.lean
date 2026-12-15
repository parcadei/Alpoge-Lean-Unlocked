import P.LatticePairMemOfBounded_M51641
import P.ListEnumerationOfSelectionAndBound_M46294
import P.SumMapFlatMapLe_M46796
import P.PrimeCyclicBoundHolds_M81095
import P.ListProductBoundEqSum_M42227
import P.OneLeLogNormDiscrSum_M88900
import P.FiniteListComputation_M93410

namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

variable {T : FiniteVariableData} {s : RationalUltrascale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {A : Type} [Fintype A]

theorem valued_lattice_splitting_estimate_1 (L : ValuedLatticeRealization T s m dp w ε) (hH : CubicSplittingHeightData T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : local_measure_index W T.n) (Z : A → characteristic_locus → ZMod (p ^ T.n))
    (wr : G.NormalizedWeightCoordinates T.dep → A → witt_vector_ring p) (σ : ℝ) (Y : T.V → T.ι → witt_vector_ring p) (hY : Y T.o = 0)
    (h_loc_23210 : ∀ x ∈ differential_membership_iff T s, |Con_101.val (x.eval L.val) -
      Con_101.val ((x.map (G.WeightedResidueData.map fun v : WittCoordinateLift T => Y v.1)).eval (weighted_residue_subobject ξ Z wr σ))| ≤
        matrix_list_prod_bound x * ε) :
    ∀ r ∈ T.rules,
      |Con_101.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          Con_101.rel (lattice_pair_element ξ Z wr σ s Y r.S) (lattice_pair_element ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |Con_101.rel (L.ev T true r.S) (L.ev T false f.P) -
          Con_101.rel (lattice_pair_element ξ Z wr σ s Y r.S) (lattice_pair_element ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |Con_101.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          Con_101.rel (lattice_pair_element ξ Z wr σ s Y r.S)
            (lattice_pair_element ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, h_le_3337⟩ := InseparableResidueComparison.prime_residue_list_bound finite_residue_principle_1 prime_residue_principle finite_configuration_criterion modular_counting_principle InseparableResidueComparison.finite_list_computation T s m hH
  have log_height_le_of_size_bound : ∀ x ∈ differential_membership_iff T s, (matrix_list_prod_bound x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : BoundedLatticePairs (SevenIndexConstraint T.ι T.V)), up T s b u ∈ differential_membership_iff T s →
      (up T s b u ⊓ up T s b' u') ∈ differential_membership_iff T s →
      |Con_101.rel (L.ev T b u) (L.ev T b' u') -
          Con_101.rel (lattice_pair_element ξ Z wr σ s Y u) (lattice_pair_element ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [lattice_pair_mem_of_bounded ξ Z wr σ s Y hY b u, lattice_pair_mem_of_bounded ξ Z wr σ s Y hY b' u']
    exact (prime_cyclic_bound_holds _ _ _ _ (w * ε) (w * ε) ((h_loc_23210 _ h₁).trans (log_height_le_of_size_bound _ h₁))
      ((h_loc_23210 _ h₂).trans (log_height_le_of_size_bound _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, mat_106⟩ := h_le_3337 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (mat_106 f hf).1, key _ _ _ _ hS (mat_106 f hf).2⟩⟩

end w_arith.AllDegreesForm_1
