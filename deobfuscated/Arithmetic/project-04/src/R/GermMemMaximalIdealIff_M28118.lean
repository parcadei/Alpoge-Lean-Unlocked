import Mathlib
import R.ProjectiveIdealOfChartGenerators_M36248
import R.CoordinateImageEqAlgebraMap_M14291
import R.ExistsGeometricBoundOfGenerators_M86160
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem germ_mem_maximal_ideal_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let h_loc_10747 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_prime_11 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal s
  exact h

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem exists_local_generators (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (d : ℕ) (f : Fin d → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (f i) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ j ∈ J₀, ∃ i, f i = c.exists_geometric_bound_of_generators j) ∧
      Ideal.span (Set.range fun i => X.presheaf.germ U x hx (f i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  let h_loc_15082 : Algebra (polynomial_space_1 k m) Γ(X, U) := c.algebra
  have h_loc_8578 : Algebra.Etale (polynomial_space_1 k m) Γ(X, U) := c.chart_algebra_etale hU
  let h_loc_10747 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_prime_11 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : ∀ t : Γ(X, U),
      algebraMap Γ(X, U) (X.presheaf.stalk x) t = X.presheaf.germ U x hx t := fun _ => rfl
  have h_loc_18213 : ∀ j : Fin m, coordinate_image_1 k m Γ(X, U) j = c.exists_geometric_bound_of_generators j := by
    intro j
    show c.blowup_chart_map (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.exists_geometric_bound_of_generators j
    exact c.chart_eval_variable j
  have hq : ∀ j ∈ J₀, coordinate_image_1 k m Γ(X, U) j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    rw [h_loc_18213 j]
    exact (germ_mem_maximal_ideal_iff hU x hx (c.exists_geometric_bound_of_generators j)).mp (hJ₀ j hj)
  obtain ⟨d, f, hf1, hf2, h_loc_17662, h_arg_14818⟩ :=
    localized_coordinate_criterion k m Γ(X, U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) J₀ hq
  refine ⟨d, f, ?_, ?_, ?_, h_arg_14818⟩
  · intro i
    exact (germ_mem_maximal_ideal_iff hU x hx (f i)).mpr (hf1 i)
  · intro j hj
    obtain ⟨i, hi⟩ := hf2 j hj
    exact ⟨i, by rw [hi, h_loc_18213 j]⟩
  · simpa only [halg] using h_loc_17662

theorem exists_finite_generator_family (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, c.exists_geometric_bound_of_generators j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.exists_geometric_bound_of_generators j) ∧
      local_coordinate_condition (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨d, f, -, h2, h3, h4⟩ :=
    exists_local_generators hU c x hx J₀
      (fun j hj => (germ_mem_maximal_ideal_iff hU x hx (c.exists_geometric_bound_of_generators j)).mpr (hJ₀ j hj))
  exact ⟨d, f, h2, h3, h4⟩

theorem exists_sections_in_maximal_ideal
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.exists_geometric_bound_of_generators j) ∧
      local_coordinate_condition (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) :=
  exists_finite_generator_family hU c x hx J₀
    (fun j hj => (germ_mem_maximal_ideal_iff hU x hx (c.exists_geometric_bound_of_generators j)).mp (hJ₀ j hj))

theorem exists_coordinate_germs (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      local_coordinate_condition (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨n, f, -, hf⟩ :=
    exists_finite_generator_family hU c x hx ∅ (by simp)
  exact ⟨n, f, hf⟩

end SchemeGeometry_7
