module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def torsion_unit_product {K : Type} [Field K] {M : Fin_101.{0} K} (N : ℕ → Sig_100 M) (p D : ℕ) (t : Kˣ) : ℕ → (Moc_101 M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * torsion_unit_product N p D t j

def witt_coefficient_matrix {p : ℕ} [Fact p.Prime] (r : ℕ) (t : witt_vector_ring p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * scalar_step_matrix r (1 : witt_vector_ring p) i l else scalar_step_matrix r (1 : witt_vector_ring p) i l

theorem map_field_element {K : Type} [Field K] {M M' : Fin_101.{0} K} {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ)
    (N : ℕ → Sig_100 M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (loc_106 Φ).toMonoidHom (torsion_unit_product N p D t j) = torsion_unit_product (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [torsion_unit_product]
  | succ j ih =>
    simp only [torsion_unit_product, map_mul, map_pow, ih]
    rw [Sig_100.map_104 (N j) h p D t]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_8
