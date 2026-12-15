module
public import P.PolynomialBoundCondition_M10082
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem parameter_fiber_mono {t : K} (ht : t ∈ exists_chart_for_parameter_fiber A y c) : t ∈ exists_chart_for_parameter_fiber B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (div_coordinate_mem_chart_1 y a c)

private abbrev chart_algebra : Algebra (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) :=
  ((exists_chart_for_parameter_fiber A y c).val.toRingHom.codRestrict (exists_chart_for_parameter_fiber B y c)
    fun t => parameter_fiber_mono y c t.2).toAlgebra

attribute [local instance] chart_algebra

private theorem parameter_fiber_chart_coe (t : exists_chart_for_parameter_fiber A y c) :
    ((algebraMap (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) t : exists_chart_for_parameter_fiber B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [parameter_fiber_chart_coe])

private theorem exists_chart_denominator_1 {z : K} (hz : z ∈ exists_chart_for_parameter_fiber B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ exists_chart_for_parameter_fiber A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using div_coordinate_mem_chart_1 y a c⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x + z) =
        algebraMap A K n * (algebraMap A K m * x) + algebraMap A K m * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ n) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ m) hz)
  | mul x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x * z) = algebraMap A K m * x * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact mul_mem hx hz

private theorem is_localization_of_fiber :
    IsLocalization (Algebra.algebraMapSubmonoid (exists_chart_for_parameter_fiber A y c) M) (exists_chart_for_parameter_fiber B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := exists_chart_denominator_1 M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [parameter_fiber_chart_coe, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [parameter_fiber_chart_coe, parameter_fiber_chart_coe] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem field_ring_compatibility_3 : chart_tensor_equiv_of_localization := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := is_localization_of_fiber (B := B) M y c
  have : Algebra.IsPushout A B (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, parameter_fiber_chart_coe]⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
