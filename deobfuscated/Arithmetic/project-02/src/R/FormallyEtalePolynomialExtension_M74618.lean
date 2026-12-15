import Mathlib
import R.IterateIdealSucc_M70167
import R.LocalizedDerivationApply_M49492

universe u v w

namespace SchemeGeometry_7

variable {k : Type u} {S : Type v} {S' : Type w}

theorem map_relative_transform_le_1 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    (J : Ideal S) :
    Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) ≤
      relative_ideal_transform_1 k (Ideal.map (algebraMap S S') J) := by
  rw [Ideal.map_le_iff_le_comap, derivative_ideal_le_iff]
  constructor
  · intro x hx
    refine Ideal.mem_comap.mpr ?_
    exact ideal_le_enlargement k _ (Ideal.mem_map_of_mem (algebraMap S S') hx)
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h := derivation_mem_differential_ideal_1 k (Ideal.map (algebraMap S S') J)
      (D.localize_derivation (S' := S') M) (Ideal.mem_map_of_mem (algebraMap S S') hx)
    rwa [Derivation.localized_derivation_apply] at h

private theorem differential_transform_of_finite_presentation [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S)
    (D : Derivation k S' S') {a : S} (ha : a ∈ J) :
    D (algebraMap S S' a) ∈ Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) := by
  obtain ⟨m, D₀, hm⟩ := Derivation.localized_derivation_nat_mul (R := k) M D
  refine (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp ?_
  rw [hm a]
  exact Ideal.mem_map_of_mem _ (derivation_mem_differential_ideal_1 k J D₀ ha)

theorem relative_transform_base_change_1 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    relative_ideal_transform_1 k (Ideal.map (algebraMap S S') J) ≤
      Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) := by
  rw [derivative_ideal_le_iff]
  refine ⟨Ideal.map_mono (ideal_le_enlargement k J), ?_⟩
  intro D x hx
  rw [IsLocalization.mem_map_algebraMap_iff M S'] at hx
  obtain ⟨⟨a, m⟩, hax⟩ := hx
  have h1 : D (x * algebraMap S S' (m : S)) = D (algebraMap S S' (a : S)) := by rw [hax]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hA : D (algebraMap S S' (a : S)) ∈ Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) :=
    differential_transform_of_finite_presentation M J D a.2
  have h_mem_1612 : algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) ∈
      Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) := Ideal.mul_mem_left _ _ hA
  have h_mem_378 : algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) ∈
      Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ideal_le_enlargement k J a.2))
  have h3 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) ∈
      Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) := by
    have h2 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) =
        algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) -
          algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) := by
      linear_combination (algebraMap S S' (m : S)) * h1 - (D (algebraMap S S' (m : S))) * hax
    rw [h2]
    exact sub_mem h_mem_1612 h_mem_378
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp
    ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp h3)

theorem formally_etale_polynomial_extension [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) = relative_ideal_transform_1 k (Ideal.map (algebraMap S S') J) :=
  le_antisymm (map_relative_transform_le_1 M J) (relative_transform_base_change_1 M J)

theorem formally_etale_coordinate_property [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (iterate_ideal_operation k r J) =
      iterate_ideal_operation k r (Ideal.map (algebraMap S S') J) := by
  induction r with
  | zero => rw [iterate_ideal_zero, iterate_ideal_zero]
  | succ r ih =>
      rw [iterate_ideal_succ, iterate_ideal_succ, ← ih, formally_etale_polynomial_extension M]

theorem relative_transform_base_change [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (relative_ideal_transform_1 k J) = relative_ideal_transform_1 k (Ideal.map (algebraMap S S') J) :=
  formally_etale_polynomial_extension (Submonoid.powers g) J

theorem iterate_ideal_operation_localization [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (iterate_ideal_operation k r J) =
      iterate_ideal_operation k r (Ideal.map (algebraMap S S') J) :=
  formally_etale_coordinate_property (Submonoid.powers g) r J

end SchemeGeometry_7
