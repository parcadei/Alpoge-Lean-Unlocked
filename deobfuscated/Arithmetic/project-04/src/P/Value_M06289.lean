module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace w_arith.AnalyticHypotheses

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def holomorphic_subalgebra (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def holomorphic_subalgebra.of_cont_diff_on (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : holomorphic_subalgebra U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def holomorphic_subalgebra.exists_countable_compatible_extension (f : holomorphic_subalgebra U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem holomorphic_subalgebra.extend_apply_coe_1 (f : holomorphic_subalgebra U) (x : U) : holomorphic_subalgebra.exists_countable_compatible_extension f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem holomorphic_subalgebra.cont_diff_on_extension (f : holomorphic_subalgebra U) : ContDiffOn ℂ ∞ (holomorphic_subalgebra.exists_countable_compatible_extension f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (holomorphic_subalgebra.extend_apply_coe_1 f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem holomorphic_subalgebra.differentiable_at_extension (f : holomorphic_subalgebra U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x :=
  ((holomorphic_subalgebra.cont_diff_on_extension f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem holomorphic_subalgebra.continuous_of_power_perturbation_bound (f : holomorphic_subalgebra U) : Continuous f.1 := by
  have h := (holomorphic_subalgebra.cont_diff_on_extension f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem holomorphic_subalgebra.fderiv_extension_eq (f : holomorphic_subalgebra U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (holomorphic_subalgebra.extend_apply_coe_1 f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem holomorphic_subalgebra.holomorphic_extension_directional_derivative (f : holomorphic_subalgebra U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x v) U := by
  exact ((holomorphic_subalgebra.cont_diff_on_extension f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def holomorphic_subalgebra.period_derivation (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (holomorphic_subalgebra U) (holomorphic_subalgebra U) where
  toFun f := holomorphic_subalgebra.of_cont_diff_on _ (holomorphic_subalgebra.holomorphic_extension_directional_derivative f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (f + g)) x v =
      fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x v + fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension g) x v
    rw [holomorphic_subalgebra.fderiv_extension_eq (f + g) (F := holomorphic_subalgebra.exists_countable_compatible_extension f + holomorphic_subalgebra.exists_countable_compatible_extension g)
      (fun y => by simp) x, ((holomorphic_subalgebra.differentiable_at_extension f x.2).hasFDerivAt.add
      (holomorphic_subalgebra.differentiable_at_extension g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (c • f)) x v = c * fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x v
    rw [holomorphic_subalgebra.fderiv_extension_eq (c • f) (F := fun y => c * holomorphic_subalgebra.exists_countable_compatible_extension f y) (fun y => by simp) x,
      ((holomorphic_subalgebra.differentiable_at_extension f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension 1) x v = 0 by
    rw [holomorphic_subalgebra.fderiv_extension_eq 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (f * g)) x v =
      f.1 x * fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension g) x v + g.1 x * fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x v by
    rw [holomorphic_subalgebra.fderiv_extension_eq (f * g) (F := holomorphic_subalgebra.exists_countable_compatible_extension f * holomorphic_subalgebra.exists_countable_compatible_extension g)
      (fun y => by simp) x, ((holomorphic_subalgebra.differentiable_at_extension f x.2).hasFDerivAt.mul
      (holomorphic_subalgebra.differentiable_at_extension g x.2).hasFDerivAt).fderiv]
    simp

theorem holomorphic_subalgebra.period_derivation_eq_coordinate (v : ι → ℂ) (f : holomorphic_subalgebra U) (x : U) :
    (holomorphic_subalgebra.period_derivation U v f).1 x = fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension f) x v := rfl

theorem holomorphic_subalgebra.period_derivation_eq (v : ι → ℂ) (f : holomorphic_subalgebra U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (holomorphic_subalgebra.period_derivation U v f).1 x = d := by
  rw [holomorphic_subalgebra.period_derivation_eq_coordinate, holomorphic_subalgebra.fderiv_extension_eq f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (holomorphic_subalgebra.differentiable_at_extension f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (holomorphic_subalgebra.extend_apply_coe_1 f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def holomorphic_subalgebra.value_1 (x : U) : holomorphic_subalgebra U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (holomorphic_subalgebra U).val

def holomorphic_subalgebra.torus_approximation_of_linear_maps (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    holomorphic_subalgebra V →ₐ[ℂ] holomorphic_subalgebra U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => holomorphic_subalgebra.exists_countable_compatible_extension f (Φ x),
    (holomorphic_subalgebra.cont_diff_on_extension f).comp hΦ hm, fun x => (holomorphic_subalgebra.extend_apply_coe_1 f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def holomorphic_subalgebra.complement_jacobian [DecidableEq ι] (f : ι → holomorphic_subalgebra U) : holomorphic_subalgebra U :=
  (Matrix.of fun s t : ι => holomorphic_subalgebra.period_derivation U (Pi.single t 1) (f s)).det

theorem holomorphic_subalgebra.jacobian_eq_det_fderiv [DecidableEq ι] (f : ι → holomorphic_subalgebra U) (x : U) :
    (holomorphic_subalgebra.complement_jacobian f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (holomorphic_subalgebra.value_1 x) (Matrix.of fun s t : ι => holomorphic_subalgebra.period_derivation U (Pi.single t 1) (f s))

theorem holomorphic_subalgebra.linear_approximation_eq_complement_jacobian [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → holomorphic_subalgebra U') (x : U) :
    (holomorphic_subalgebra.complement_jacobian fun s => holomorphic_subalgebra.torus_approximation_of_linear_maps Φ hΦ hm (f s)).1 x =
      (holomorphic_subalgebra.complement_jacobian f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have h_diff_47 : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (holomorphic_subalgebra.exists_countable_compatible_extension (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [holomorphic_subalgebra.jacobian_eq_det_fderiv, holomorphic_subalgebra.jacobian_eq_det_fderiv, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have pairing_sub_left : ∀ y : U, (holomorphic_subalgebra.torus_approximation_of_linear_maps Φ hΦ hm (f s)).1 y = (holomorphic_subalgebra.exists_countable_compatible_extension (f s) ∘ Φ) y :=
    fun y => (holomorphic_subalgebra.extend_apply_coe_1 (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, holomorphic_subalgebra.fderiv_extension_eq _ pairing_sub_left x,
    fderiv_comp (x : ι → ℂ) (holomorphic_subalgebra.differentiable_at_extension (f s) (hm x.2)) h_diff_47]
  simp [LinearMap.toMatrix'_apply, L]

theorem holomorphic_subalgebra.eq_zero_of_eventually_zero_1 (hU : Convex ℝ (U : Set (ι → ℂ))) (f : holomorphic_subalgebra U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have h_cont_3 : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage h_cont_3
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ h_le_8814
    have h_loc_7153 : (θ : ℂ) + μ = 1 := by exact_mod_cast h_le_8814
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * h_loc_7153.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ h_le_8814
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => holomorphic_subalgebra.exists_countable_compatible_extension f (ℓ t)) S := fun t ht =>
    ((holomorphic_subalgebra.differentiable_at_extension f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, holomorphic_subalgebra.exists_countable_compatible_extension f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz h_loc_11508
    rw [show z = (⟨z, h_loc_11508⟩ : U).1 from rfl, holomorphic_subalgebra.extend_apply_coe_1]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using h_cont_3.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem holomorphic_subalgebra.holomorphic_subalgebra_is_domain (hU : Convex ℝ (U : Set (ι → ℂ))) (eva_108 : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (holomorphic_subalgebra U) := by
  obtain ⟨x₀, hx₀⟩ := eva_108
  have : Nontrivial (holomorphic_subalgebra U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : holomorphic_subalgebra U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (holomorphic_subalgebra U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (holomorphic_subalgebra.eq_zero_of_eventually_zero_1 hU g x ?_)
    filter_upwards [(holomorphic_subalgebra.continuous_of_power_perturbation_bound f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : holomorphic_subalgebra U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end w_arith.AnalyticHypotheses
