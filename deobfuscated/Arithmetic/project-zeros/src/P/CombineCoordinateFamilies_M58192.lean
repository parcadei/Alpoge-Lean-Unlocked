module
public import P.ExistsAnnihilatorModPrincipal_M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

def witt_root_index (E : BlowupSequenceOpenCover L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance witt_root_index_ne_zero (E : BlowupSequenceOpenCover L) (j : ℕ) : NeZero (witt_root_index E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def combine_coordinate_families {D : Type} {q q' : ℕ} (X : characteristic_locus → mem_of_coordinate_extension D q) (Y : characteristic_locus → mem_of_coordinate_extension D q') : characteristic_locus → mem_of_coordinate_extension D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def witt_matrix_coordinates (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top :=
  fun i ω j => (((E.matrix_prime_power_coordinates G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def lift_coordinate_family (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
