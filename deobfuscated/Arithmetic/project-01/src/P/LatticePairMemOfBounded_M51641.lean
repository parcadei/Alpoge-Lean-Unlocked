import P.WeightedResidueSubobject_M74154
import P.MapWeightedResidueZero_M85996

namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E.PrimeListAlgorithms
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

variable {T : FiniteVariableData} {p : ℕ} [Fact p.Prime] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {A : Type} [Fintype A]

theorem lattice_pair_mem_of_bounded (ξ : local_measure_index W T.n) (Z : A → characteristic_locus → ZMod (p ^ T.n))
    (w : G.NormalizedWeightCoordinates T.dep → A → witt_vector_ring p) (σ : ℝ) (s : RationalUltrascale) (Y : T.V → T.ι → witt_vector_ring p) (hY : Y T.o = 0)
    (b : Bool) (x : BoundedLatticePairs (SevenIndexConstraint T.ι T.V)) :
    lattice_pair_element ξ Z w σ s Y x =
      ((up T s b x).map (G.WeightedResidueData.map fun v : WittCoordinateLift T => Y v.1)).eval (weighted_residue_subobject ξ Z w σ) := by
  have hf : (fun v : WittCoordinateLift T => Y v.1) 0 = 0 := hY
  unfold lattice_pair_element up
  rw [map_bind_lattice_pairs]
  congr 2
  funext a
  exact (residue_map_comp s (fun v : WittCoordinateLift T => Y v.1) hf (fun v => ((v, b) : WittCoordinateLift T)) a).symm

end w_arith.AllDegreesForm_1
