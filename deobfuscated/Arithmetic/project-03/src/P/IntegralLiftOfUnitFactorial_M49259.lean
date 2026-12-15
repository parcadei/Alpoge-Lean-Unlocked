module
public import P.SiegelActionOfPeriodRelation_M13323
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private theorem integral_lift_of_unit_factorial (scaled_root_bound : differential_bound_condition_2) {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] {ι : Type} (w : ι → B)
    (u : ι → A) (k : ℕ) (hinj : Function.Injective (algebraMap A B)) (hk : IsUnit (k : A))
    (hu : ∀ i, algebraMap A B (u i) = w i ^ k)
    (h_loc_12721 : ∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i)
    (hgen : Algebra.adjoin A (Set.range w) = ⊤) (i : ι) (hi : u i ≠ 0)
    (h_arg_7428 h_arg_12679 : Type) [CommRing h_arg_7428] [CommRing h_arg_12679] [Algebra A h_arg_7428] [Algebra B h_arg_12679]
    [IsLocalization.Away (u i) h_arg_7428] [IsLocalization.Away (algebraMap A B (u i)) h_arg_12679]
    [Algebra h_arg_7428 h_arg_12679]
    (hcomp : ∀ a, algebraMap h_arg_7428 h_arg_12679 (algebraMap A h_arg_7428 a) = algebraMap B h_arg_12679 (algebraMap A B a)) :
    Algebra.Etale h_arg_7428 h_arg_12679 := by
  have hi' : algebraMap A B (u i) ≠ 0 := fun h ↦ hi (hinj (by rw [h, map_zero]))
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hi
  have hle' := powers_le_nonZeroDivisors_of_noZeroDivisors hi'
  have : IsDomain h_arg_7428 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (u i)) h_arg_7428 hle
  have : IsDomain h_arg_12679 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (algebraMap A B (u i))) h_arg_12679 hle'
  have : IsIntegrallyClosed h_arg_7428 := isIntegrallyClosed_of_isLocalization h_arg_7428 _ hle
  have hinv : ∀ m : ℕ, ∃ c : h_arg_7428,
      algebraMap h_arg_7428 h_arg_12679 c * algebraMap B h_arg_12679 (algebraMap A B (u i)) ^ m = 1 := by
    intro m
    obtain ⟨v, wed_100⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := h_arg_7428) (u i) m
    refine ⟨↑v⁻¹, ?_⟩
    rw [← hcomp, ← map_pow, ← wed_100, ← map_mul, Units.inv_mul, map_one]
  refine scaled_root_bound h_arg_7428 h_arg_12679 (algebraMap B h_arg_12679 (w i)) (algebraMap A h_arg_7428 (u i)) k ?_ ?_
    (IsLocalization.Away.algebraMap_isUnit (u i)) (by rw [hcomp, hu, map_pow]) ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (u i) x
    have h1 : algebraMap B h_arg_12679 (algebraMap A B a) = 0 := by
      rw [← hcomp, ← ha, map_mul, hx, zero_mul]
    have h2 : a = 0 := (map_eq_zero_iff _ hinj).mp
      ((map_eq_zero_iff _ (IsLocalization.injective (M := Submonoid.powers _) h_arg_12679 hle')).mp h1)
    rw [h2, map_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S := h_arg_7428) (u i)).ne_zero)
  · simpa using hk.map (algebraMap A h_arg_7428)
  · have hB : ∀ b : B, algebraMap B h_arg_12679 b ∈ Algebra.adjoin h_arg_7428 {algebraMap B h_arg_12679 (w i)} := by
      intro b
      have hb : b ∈ Algebra.adjoin A (Set.range w) := hgen ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨a, n, han⟩ := h_loc_12721 i j
        obtain ⟨c, hc⟩ := hinv n
        have han' := congrArg (algebraMap B h_arg_12679) han
        simp only [map_mul, map_pow] at han'
        have : algebraMap B h_arg_12679 (w j) =
            algebraMap h_arg_7428 h_arg_12679 (c * algebraMap A h_arg_7428 a) * algebraMap B h_arg_12679 (w i) := by
          rw [map_mul, hcomp]
          linear_combination algebraMap h_arg_7428 h_arg_12679 c * han' - algebraMap B h_arg_12679 (w j) * hc
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (Set.mem_singleton _))
      | algebraMap a =>
        rw [← hcomp]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    rw [eq_top_iff]
    rintro x -
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B (u i)) x
    obtain ⟨c, hc⟩ := hinv n
    have : x = algebraMap h_arg_7428 h_arg_12679 c * algebraMap B h_arg_12679 b := by
      linear_combination algebraMap h_arg_7428 h_arg_12679 c * hb - x * hc
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hB b)

theorem integral_differential_criterion_2 : differential_integrality_property_1 := by
  intro scaled_root_bound A B _ _ _ _ _ _ ι _ w u k hinj hk hu hlo_136 h_loc_12721 hgen
  rw [← RingHom.etale_algebraMap]
  have hs : Ideal.span (Set.range u \ {0}) = ⊤ := by
    rw [eq_top_iff, ← hlo_136, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : u j = 0
    · rw [hj]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨⟨j, rfl⟩, hj⟩
  refine RingHom.Etale.ofLocalizationSpan.ofIsLocalization' RingHom.Etale.respectsIso _ _ hs ?_
  rintro ⟨r, ⟨j, rfl⟩, hj⟩
  refine ⟨Localization.Away (u j), Localization.Away (algebraMap A B (u j)), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  show RingHom.Etale (IsLocalization.Away.map _ _ (algebraMap A B) (u j))
  let := (IsLocalization.Away.map (Localization.Away (u j))
    (Localization.Away (algebraMap A B (u j))) (algebraMap A B) (u j)).toAlgebra
  exact integral_lift_of_unit_factorial scaled_root_bound w u k hinj hk hu h_loc_12721 hgen j hj _ _
    (fun a ↦ by simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq])

end w_arith.AbelianHeights_1
