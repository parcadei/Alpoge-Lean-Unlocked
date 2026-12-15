import P.FiniteCoordinateOrbit_M30883
import P.ExistsUniformTraceBound_M76122

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.ResidueCoordinates_2
open Matrix NumberFieldEmbeddings_1 CategoryTheory AlgebraicGeometry

theorem valuation_comparison_of_linear_forms {K : Eff_100.Equ_100} {A : Eff_100.Abe_100 K} {e : Eff_100.Alg_100 →+* ℂ} (F : Com_100 A e (Eff_100.dim A))
    {U : A.X.left.Opens} {t : Fin (Eff_100.dim A) → Γ(A.X.left, U)}
    {u : (Fin (Eff_100.dim A) → ℂ) →+ Eff_100.WittCoordinateLift A (e.comp (algebraMap K _))} (x : Eff_100.AbelianUniformizationCondition t u) :
    ∃ P, Dua_100 u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : PairedCoreHypotheses.AbelianUniformizationCondition (X := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : PairedCoreHypotheses.AbelianUniformizationCondition (X := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) F.parameter F.exp := ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  obtain ⟨T, h⟩ := abelian_exponential_compatibility (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (e := e) a b
  obtain ⟨T', h'⟩ := abelian_exponential_compatibility (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (e := e) b a
  exact ⟨_, is_transcendence_basis_sum_elim u F.exp h h' ⟨F.flat_graded_frame.2, F.kernel, F.flat_graded_frame.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem exists_computable_theta_level {K : Eff_100.Equ_100} {A : Eff_100.Abe_100 K} {e : Eff_100.Alg_100 →+* ℂ} {g : ℕ} (F : Com_100 A e g)
    (s : Eff_100.compatible_group_actions K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : polynomial_map_family_condition g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).derivation_compatibility_of_realizations =
      Eff_100.specMap_1 τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).derivation_compatibility_of_realizations) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : polynomial_map_family_condition g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      Eff_100.WittCoordinateLift.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (Eff_100.WittCoordinateLift.map A (i := algebraMap K Eff_100.Alg_100) e rfl) :=
    PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e rfl
  refine (F.exponent_comparison s n m q).1 (inj (Eff_100.WittCoordinateLift.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : Eff_100.Alg_100 →+* Eff_100.Alg_100) = τ.comp e := RingHom.ext h
  show Eff_100.specMap_1 e ≫ Eff_100.specMap_1 (s.1 : Eff_100.Alg_100 →+* Eff_100.Alg_100) ≫ P.derivation_compatibility_of_realizations =
    Eff_100.specMap_1 τ ≫ Eff_100.specMap_1 e ≫ P.derivation_compatibility_of_realizations
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end TorsionPoints_1.P.ResidueCoordinates_2

open TorsionPoints_1.P.ResidueCoordinates_2 Matrix in
theorem TorsionPoints_1.P.torsion_estimate_of_differential (res : TorsionPoints_1.analytic_map_differential_bound) : TorsionPoints_1.exists_period_pairing_of_finite_orbit := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := valuation_comparison_of_linear_forms F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ TorsionPoints_1.ThetaLevelHypotheses (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine coordinate_derivative_of_simple_root e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (exi_114 (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := exists_computable_theta_level F (TorsionPoints_1.exists_independent_descent (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
