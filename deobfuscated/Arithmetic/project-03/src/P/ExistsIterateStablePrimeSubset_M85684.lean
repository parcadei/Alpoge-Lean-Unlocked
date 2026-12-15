import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.ExistsChartForParameterFiber_M57298
import P.ExistsUniformValuationBoundOfIsAlgebra_M10839
import P.SubmoduleTopologyProperty_M42673
import P.WittLiftCompStructureMap_M18501
import P.PointMapInjective_M26732

namespace is_dependent_over_set

open CategoryTheory AlgebraicGeometry Limits MvPolynomial int_106 PairedCoreHypotheses
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : Alg_100 →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {c : SmoothCoordinateFrame A.X ι} {c' : SmoothCoordinateFrame B.X κ}
  {u : E →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))} {u' : E' →+ WittCoordinateLift B (e.comp (algebraMap F Alg_100))}
set_option linter.unusedSectionVars false
namespace PeriodIsogenyData

open Filter Topology

theorem etale_solution_ne_zero {σ : K →+* ℂ} {P : WittCoordinateLift A σ} {x : ι → ℂ} (h : c.EtaleSolution P.derivation_compatibility_of_realizations x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem block_upper_half_plane_eq {σ : K →+* ℂ} {P Q : WittCoordinateLift A σ} {x y : ι → ℂ} (h : c.EtaleSolution P.derivation_compatibility_of_realizations x) (k : c.EtaleSolution Q.derivation_compatibility_of_realizations y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (SmoothCoordinateFrame.EtaleSolution.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => etale_solution_ne_zero h (by rw [e, z, zero_smul])
    exact WittCoordinateLift.ext (congrArg (·.left) (SmoothCoordinateFrame.EtaleSolution.ext c (P := P.hom) (Q := Q.hom) h
      ((SmoothCoordinateFrame.EtaleSolution.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem exists_s_integer_to_valuation_subring {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = specMap_1 Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem integral_of_derivation_valuation_bounds (h : Gal_100 e Λ f) (k : AbelianUniformization e A c Λ f u) : AnalyticGeometry.DifferentiablePointGerm u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ c.U j := fun z hz =>
    (SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber c (k.co z) j).1.2 hz.isUnit
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun z hz => exists_s_integer_to_valuation_subring (c.vanishing_of_homogeneous_saturation j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).derivation_compatibility_of_realizations (c.U j) s) ∧
      (u z).derivation_compatibility_of_realizations = specMap_1 (Z' z) ≫ (c.vanishing_of_homogeneous_saturation j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨map_zeta_ratio_inv_action z hz, determinant_product_equations_of_fintype z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K Alg_100))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (AnalyticGeometry.differentiable_at_div_zero (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := AnalyticGeometry.exists_differentiable_local_chart (c.vanishing_of_homogeneous_saturation j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(shifted_commutator_sandwich_eq_zero.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    mul_106.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem lie_102 {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem exists_theta_mem_mul_with_smul_identity {G : Type} [AddCommGroup G] {v : E' →+ G} (wed_100 : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := lie_102 (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem countable_of_sharp_mordell (h : Gal_100 e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.exists_integer_basis_of_coeff_bound
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem exists_linear_map_of_surjective_germ {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ WittCoordinateLift A σ} (wed_100 : AbelianUniformizationCondition t v) {w : E →+ WittCoordinateLift A σ} (hw : AnalyticGeometry.DifferentiablePointGerm w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (AnalyticGeometry.prime_specialization_of_uniformizer wed_100).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.integral_of_derivation_valuation_bounds _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact wed_100.mem)).2.hasFDerivAt)
  have := (AnalyticGeometry.prime_specialization_of_uniformizer wed_100).1.1
  exact ⟨_, exists_theta_mem_mul_with_smul_identity (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem exists_continuous_linear_equiv_uniformization (h : Gal_100 e Λ f) (k : AbelianUniformization e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))} (wed_100 : AbelianUniformizationCondition t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := exists_linear_map_of_surjective_germ wed_100 (integral_of_derivation_valuation_bounds h k) k.surj
  have := countable_of_sharp_mordell h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := lie_102 (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end PeriodIsogenyData

open PeriodIsogenyData

theorem tensor_map_left_injective (A : Abe_100 K) (e : Alg_100 →+* ℂ) :
    Function.Injective fun P : TranslatedThresholdFamily A => WittCoordinateLift.map A e rfl P :=
  point_map_injective A e rfl

theorem AbelianUniformization.exists_iterate_stable_prime_subset (k : AbelianUniformization e A c Λ f u) (z : E) : (∃ P : TranslatedThresholdFamily A, WittCoordinateLift.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → Alg_100), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.exists_etale_solution P.derivation_compatibility_of_realizations
    obtain ⟨a, ha⟩ := (block_upper_half_plane_eq (k.co z) (Q := WittCoordinateLift.map A e rfl P) (SmoothCoordinateFrame.EtaleSolution.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => etale_solution_ne_zero (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c (algebraMap K Alg_100) e (P := (u z).hom) (x := y)
      ((SmoothCoordinateFrame.EtaleSolution.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, WittCoordinateLift.ext h2⟩

theorem AbelianUniformization.exists_independent_descent (k : AbelianUniformization e A c Λ f u) {g : compatible_group_actions K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : TranslatedThresholdFamily A} {z : E} (hP : WittCoordinateLift.map A e rfl P = u z) (w : E) :
    WittCoordinateLift.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine block_upper_half_plane_eq ?_ (k.co w)
  have := SmoothCoordinateFrame.EtaleSolution.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, spectrum_derivation_naturality, ← Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : Alg_100 →+* Alg_100) from RingHom.ext hσ, ← exists_dvd_of_box_dimension.spec_map_comp_2,
    Category.assoc] at this
  exact this

theorem AbelianUniformization.dim (h : Gal_100 e Λ f) (k : AbelianUniformization e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := dedekind_field_geometry K A
  obtain ⟨v, wed_100⟩ := a.exp (e.comp (algebraMap K Alg_100))
  obtain ⟨M, -⟩ := exists_continuous_linear_equiv_uniformization h k wed_100
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem AbelianUniformization.exp (h : Gal_100 e Λ f) (k : AbelianUniformization e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))} (hw : AbelianUniformizationCondition t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := dedekind_field_geometry K A
  obtain ⟨v, wed_100⟩ := a.exp (e.comp (algebraMap K Alg_100))
  obtain ⟨M, hM⟩ := exists_continuous_linear_equiv_uniformization h k wed_100
  obtain ⟨N, h1, h2⟩ := exists_linear_map_of_surjective_germ wed_100 (AnalyticGeometry.differentiable_germ_of_uniformization hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end is_dependent_over_set
