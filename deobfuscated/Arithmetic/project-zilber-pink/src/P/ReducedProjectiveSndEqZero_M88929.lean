module
public import P.DistLeOfRareResidueError_M33057
public import P.EventuallyAvoidSmallDivisors_M72055

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisEmbeddings_3

open Classical in
def reduced_projective_point {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem reduced_projective_snd_eq_zero {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (weighted_atlas_transform.field_range_le_of_ratios_generate (reduced_projective_point f g)).1 + f (g 0 1) * (weighted_atlas_transform.field_range_le_of_ratios_generate (reduced_projective_point f g)).2 = 0 := by
  unfold reduced_projective_point
  split_ifs with h
  · simp [weighted_atlas_transform.field_range_le_of_ratios_generate, h]
  · simp only [weighted_atlas_transform.field_range_le_of_ratios_generate, OnePoint.elim_some]
    field_simp
    ring

theorem minor_zero_of_common_kernel {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra eva_108
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left eva_108
  · exact (mul_eq_zero.1 h2).resolve_left eva_108

theorem reduced_projective_injective {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) :
    Function.Injective fun v => reduced_projective_point (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) := by
  intro v v' h_loc_23247
  by_contra eva_108
  apply hap eva_108
  have hw := reduced_projective_snd_eq_zero (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v')
  rw [← show reduced_projective_point (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) = reduced_projective_point (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v') from h_loc_23247] at hw
  have := minor_zero_of_common_kernel (algebraMap (𝓞 L) L) (weighted_atlas_transform.one_point_factor_ne_zero _) (reduced_projective_snd_eq_zero _ (exists_factorial_unit_threshold_of_std v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end GaloisEmbeddings_3

end com_125.Field.Quantitative_1
