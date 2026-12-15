import P.NumberFieldHeightBoundCondition_M45419

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace PolynomialSubstitution_1

theorem generic_point_of_homogeneous_vanishing {F : Type} [Field F] (V : HomogeneousPrimeIdeal F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.DifferentialGenericPoint x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem rename_fin_cast_self {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end PolynomialSubstitution_1

open PolynomialSubstitution_1 in
theorem polynomial_parameter_bound_5 : derivation_condition := by
  intro h_loc_12207 hC hHG k _ _ _ N G h_loc_23757 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, trace_bound_of_entry_bounds, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_fin_cast_self] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_389 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_loc_23757 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have h_loc_24907 : NoEntireCurve_1 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} := by
    intro f hf h_ne_zero_128
    refine hG f hf fun z => ⟨(h_ne_zero_128 z).1, fun g hg => ?_⟩
    have h := (h_ne_zero_128 z).2 _ (h_mem_389 g hg)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨h_loc_1143, m, ω, hω, hreg⟩ := hHG F V n hn trace_bound_of_entry_bounds h_loc_24907
  have h_loc_5913 : IsGeneralType_1 F V.coordinate_field_of_two_families n := ⟨h_loc_1143, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, h_loc_3896, h_arg_6593, h_arg_12641⟩ := h_loc_12207 F V n hn h_loc_5913 F
  refine h_arg_6593 ((key G' e h_loc_3896).1 fun x hx => h_arg_12641 x.rep ?_)
  exact generic_point_of_homogeneous_vanishing V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end w_arith.Hyperbolic_1
