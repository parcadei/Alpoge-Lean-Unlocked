module
public import P.UniformizationProjectiveTransform_M83414
public import P.ErrorBoundTransform_M77087
public import P.FundamentalIntervalProfileBound_M46695
public import P.PrimeIntervalScaleBound_M99365
public import P.IntCastInjectiveOfSevenLe_M09124
public import P.DetOneFamilyEstimate_M26220
public import P.UniformFamilyIntegralBound_M08896
public import P.ProfileSequenceBound_M29175
public import P.PrimeIdealExtensionStep_M92068
public import P.SpecialLinearIntertwining_M92491
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeDistribution_10

def integer_matrix (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem exists_separated_integer_matrices :
    (∀ v : Fin 3, (integer_matrix (polynomial_bound_by_sixth_power v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => integer_matrix (polynomial_bound_by_sixth_power v) 0 0 * integer_matrix (polynomial_bound_by_sixth_power v') 0 1 -
        integer_matrix (polynomial_bound_by_sixth_power v) 0 1 * integer_matrix (polynomial_bound_by_sixth_power v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, valued_linear_size (integer_matrix (polynomial_bound_by_sixth_power v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, integer_matrix (polynomial_bound_by_sixth_power v) 0 0 * ((6, 1) : ℤ × ℤ).1 + integer_matrix (polynomial_bound_by_sixth_power v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [integer_matrix, polynomial_bound_by_sixth_power, Matrix.det_fin_two]
  · intro v v' h_loc_23247
    fin_cases v <;> fin_cases v' <;> simp_all [integer_matrix, polynomial_bound_by_sixth_power]
  · intro v
    unfold valued_linear_size
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [integer_matrix, polynomial_bound_by_sixth_power]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [integer_matrix, polynomial_bound_by_sixth_power]
  · unfold ht
    norm_num

theorem uniform_add_mul {R : Type} [CommRing R] [Fintype R] {A B : characteristic_locus → R} (h : siegel_uniformization_1 (exi_114 A B))
    (c : R) : siegel_uniformization_1 fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : siegel_uniformization_1 fun ω => e (exi_114 A B ω) := h.comp (uniform_fibers_of_equiv e)
  exact siegel_uniformization_1.exists_level_three_translate (E' := B) (by simpa [e, exi_114] using h2)

open Classical in
theorem finite_point_modification_of_agreement {A : DenseRationalPlaceSystem} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F)
    (hz : ∀ v, z ((((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = y v) :
    finite_point_modification (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z
        (((6 : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      int_109 (P : ℕ) (fun i => ((polynomial_bound_by_sixth_power i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun x => z (exists_intermediate_field_with_indep_generators (P : ℕ) x)) (fun i => by rw [ScaledFiltrationCompatibility.exists_fixed_frame_representative_2]; exact hz i) 6,
    ← Ari_102.Pri_101.PrimeResidueArithmetic.real_place_factor_reindex_1, ScaledFiltrationCompatibility.exists_fixed_frame_representative_2]
  congr 1
  ext x
  simp [ScaledFiltrationCompatibility.filtration_data_of_injective_cast, ScaledFiltrationCompatibility.exists_fixed_frame_representative_2]

end PrimeDistribution_10

end com_125
