import Mathlib
import R.GermMemMaximalIdealIff_M28118
import R.ExistsGeometricBoundOfGenerators_M86160
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

private theorem nontrivial_sections_of_point (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Nontrivial Γ(X, U) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have := hs
  have h1 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [Subsingleton.elim (1 : Γ(X, U)) 0]
    exact Ideal.zero_mem _
  exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem ideal_le_prime_of_mem_support_1 (I : X.IdealSheafData)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hxI : x ∈ I.support) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hx).mp hxI
  rw [Scheme.mem_zeroLocus_iff] at h1
  intro f hf
  rw [← germ_mem_maximal_ideal_iff hU x hx f, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact h1 f hf ((X.mem_basicOpen f x hx).mpr hu)

private theorem generator_indices_eq (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (x : X) (hx : x ∈ U) : Function.Injective c.exists_geometric_bound_of_generators := by
  let inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.chart_algebra_etale hU
  have : Nontrivial Γ(X, U) := nontrivial_sections_of_point hU x hx
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have := Module.Flat.isTorsionFree (R := MvPolynomial (ULift.{u} (Fin m)) k) (M := Γ(X, U))
  have h_inj_13 : Function.Injective
      (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj : Function.Injective ⇑c.blowup_chart_map := h_inj_13
  intro a b hab
  have h1 : (MvPolynomial.X (ULift.up a) : MvPolynomial (ULift.{u} (Fin m)) k)
      = MvPolynomial.X (ULift.up b) := by
    apply hinj
    rw [EtaleCoordinateChart.chart_eval_variable, EtaleCoordinateChart.chart_eval_variable, hab]
  have h2 : (ULift.up a : ULift.{u} (Fin m)) = ULift.up b := MvPolynomial.X_injective h1
  exact congrArg ULift.down h2

theorem card_le_stalk_krull_dim (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (blo_104 : ∀ j ∈ J, c.exists_geometric_bound_of_generators j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨d, f, -, hf2, -, hd⟩ :=
    exists_local_generators hU c x hx J
      (fun j hj => (germ_mem_maximal_ideal_iff hU x hx (c.exists_geometric_bound_of_generators j)).mpr (blo_104 j hj))
  rw [← hd]
  rcases Finset.eq_empty_or_nonempty J with rfl | h_loc_4412
  · simp only [Finset.card_empty]
    exact_mod_cast Nat.zero_le d
  · obtain ⟨j₀, degree_budget⟩ := h_loc_4412
    obtain ⟨i₀, -⟩ := hf2 j₀ degree_budget
    have hch : ∀ j : Fin m, ∃ i : Fin d, j ∈ J → f i = c.exists_geometric_bound_of_generators j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨i, hi⟩ := hf2 j hj
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => absurd h hj⟩
    choose g hg using hch
    have is_unit_of_matrix_base_change : ∀ a ∈ J, g a ∈ (Finset.univ : Finset (Fin d)) := fun a _ => Finset.mem_univ _
    have h_loc_19561 : Set.InjOn g (J : Set (Fin m)) := by
      intro a ha b hb hab
      have h1 : c.exists_geometric_bound_of_generators a = c.exists_geometric_bound_of_generators b := by
        rw [← hg a (Finset.mem_coe.mp ha), ← hg b (Finset.mem_coe.mp hb), hab]
      exact generator_indices_eq hU c x hx h1
    have hcard : J.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card_of_injOn g is_unit_of_matrix_base_change h_loc_19561
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard

theorem coordinate_card_le_krull_dim (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (blo_104 : ∀ j ∈ J, X.presheaf.germ U x hx (c.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
  card_le_stalk_krull_dim hU c x hx J
    (fun j hj => (germ_mem_maximal_ideal_iff hU x hx (c.exists_geometric_bound_of_generators j)).mp (blo_104 j hj))

theorem coordinate_mem_prime
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (j : Fin m) (D : X.IdealSheafData) (hD : restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    (x : X) (hx : x ∈ U) (hxD : x ∈ D.support) :
    c.exists_geometric_bound_of_generators j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : D.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' ((({j} : Finset (Fin m))) : Set (Fin m))) :=
    EtaleCoordinateChart.ideal_eq_span_coordinates c hU D {j} hD
  have h2 : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_prime_of_mem_support_1 D hU hx hxD
  refine h2 ?_
  rw [h1]
  exact Ideal.subset_span ⟨j, by simp, rfl⟩

end SchemeGeometry_7
