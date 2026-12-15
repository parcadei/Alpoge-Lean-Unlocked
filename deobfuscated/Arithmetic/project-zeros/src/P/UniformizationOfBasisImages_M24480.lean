module

public import P.ExistsResidueSpecialization_M51817
public import P.PairingIncrementsNonneg_M34854
public import P.UniformizationOfBasisImages_M24216
public import P.UniformizationRowSum_M24948
public import P.CorrectedBlockApply_M39989
public import P.SpecializationEqOfRelations_M26815
public import P.UniformResidueTriple_M64910

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

namespace rational_scale_bound

variable (S : rational_scale_bound)

theorem modulus_eq_prime_mul (j : ℕ) : S.N j = S.P * S.residue_specialization_index j :=
  GeneratedSubspace.modulus_eq_prime_mul S j

theorem level_eq_mul_next (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  GeneratedSubspace.level_eq_mul_next S j hj

theorem count_zero_eq : S.N 0 = S.Ω * S.weighted_residue_transform :=
  GeneratedSubspace.count_zero_eq S

end rational_scale_bound

variable {D : Type} [Fintype D] [DecidableEq D]

namespace invariant_pair_family

variable {S : rational_scale_bound} (L : invariant_pair_family S D)

theorem filtered_sign_index_mod (j : ℕ) (a T : ℤ) : filtered_sign_index S.P j a T % S.P = T % S.P :=
  GeneratedSubspace.filtered_sign_index_mod S j a T

theorem filtered_index_div_eq (j : ℕ) (a T : ℤ) : (a + root_weight_of_positive_form j * filtered_sign_index S.P j a T) / S.P = a / S.P :=
  GeneratedSubspace.filtered_index_div_eq S j a T

theorem abs_filtered_sign_index_lt (j : ℕ) (a T : ℤ) : |filtered_sign_index S.P j a T| < S.P :=
  GeneratedSubspace.abs_filtered_sign_index_lt S j a T

theorem abs_coordinate_le_omega (j : ℕ) (ω : characteristic_locus) (c : D) : |L.T j ω c| ≤ S.Ω :=
  GeneratedSubspace.abs_coordinate_le_omega L j ω c

theorem uniformization_of_basis_images (j : ℕ) (hj : j ≤ S.r) :
    siegel_uniformization_1 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.uniformization_of_basis_images L j hj

theorem change_modulus_eq_delta (j : ℕ) (ω : characteristic_locus) : change_residue_modulus S.P (L.X' j ω) = L.δ j ω :=
  GeneratedSubspace.change_modulus_eq_delta L j ω

theorem mismatch_measure_le (j : ℕ) (hj : j < S.r) :
    thi_100 (fun ω => coe_div_1 S.P (S.residue_specialization_index j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.mismatch_measure_le L j hj

theorem observable_coordinates_of_pair : observable_relation (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  GeneratedSubspace.observable_coordinates_of_pair L

theorem uniform_level_family : siegel_uniformization_1 fun ω (j : Fin S.r) => L.H j ω :=
  ResidueCoordinates_1.uniform_level_family L

theorem siegel_uniformization_of_coloring : ∃ (m : ℕ) (C : characteristic_locus → Fin m),
    siegel_uniformization_1 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ observable_relation C (fun ω => (L.V ω, L.A ω)) ∧
      observable_relation (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  ResidueCoordinates_1.siegel_uniformization_of_coloring L

theorem residue_triple_to_digits (j : ℕ) (hj : j < S.r) :
    observable_relation (fun ω => (L.exists_residue_specialization (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  CommonMeasureFamily.residue_triple_to_digits L j hj

theorem digits_to_residue_triple (j : ℕ) (hj : j < S.r) :
    observable_relation (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.exists_residue_specialization (j + 1) ω, L.V ω, L.A ω)) :=
  CommonMeasureFamily.digits_to_residue_triple L j hj

theorem uniform_residue_triple : siegel_uniformization_1 fun ω => (L.exists_residue_specialization S.r ω, L.V ω, L.A ω) :=
  BasedComparisonFamily.uniform_residue_triple L

end invariant_pair_family

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1
