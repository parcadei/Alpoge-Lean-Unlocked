import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.ExistsFinitePointwiseStabilizerWitness_M16361
import P.ExistsSectionDerivativeMatrix_M15157
import P.ExistsNonzeroGenericPoint_M37638
import P.DisjointAverageNormDistBounds_M69450
import P.AnalyticLocalSection_M34617
import P.TaggedMatrixPreservation_M68081

namespace finite_place_sum.ThetaLevelHypotheses

open complex_coordinate_families_condition
open int_106 PairedCoreHypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem ring_hom_comp_compatible {K : Equ_100} {A : Abe_100 K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : WittCoordinateLift A i) :
    WittCoordinateLift.map A ψ' h' (WittCoordinateLift.map A ψ h P) = WittCoordinateLift.map A χ h'' P := by
  subst w
  apply WittCoordinateLift.ext
  show CategoryTheory.CategoryStruct.comp (specMap_1 ψ')
    (CategoryTheory.CategoryStruct.comp (specMap_1 ψ) P.derivation_compatibility_of_realizations) = _
  rw [← CategoryTheory.Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2]
  rfl

variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits EffectiveFaltings_1 GeometricLimits TensorProduct AnalyticGeometry
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem abelian_variety_embedding_compatibility {F : Equ_100} {B : Abe_100 F} {φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily B} (h : CommutingLefschetzData φ) (a : AnalyticLocalSection A) (b : AnalyticLocalSection B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) Alg_100, ∀ (e : Alg_100 →+* ℂ) σ σ' (p : e.comp (algebraMap K Alg_100) = σ)
      (p' : e.comp (algebraMap F Alg_100) = σ') (u : _ →+ WittCoordinateLift A σ) (v : _ →+ WittCoordinateLift B σ'), AbelianUniformizationCondition a.t u → AbelianUniformizationCondition b.t v →
        ∀ z, maximal_valuation_difference.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := nonempty_split_invariant_frame A
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_mem_1062⟩ := a.exp (e₀.comp (algebraMap K Alg_100))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F Alg_100))
  obtain ⟨c, hc⟩ := C.exists_section_derivative_matrix (C.chart_preimage_le.1 (u₀.map_zero ▸ h_mem_1062.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] Alg_100)) ⟶ maximal_valuation_difference.disjoint_average_norm_dist_bounds A := pullback.lift
    (map_aeval_eq_zero_of_ker_le (includeLeft (R := K) (S := K) (B := Alg_100)).toRingHom ≫ affine_lie_morphism_of_torsion_fixed C.θ)
    (map_aeval_eq_zero_of_ker_le (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show affine_lie_morphism_of_torsion_fixed C.θ ≫ A.X.hom = map_aeval_eq_zero_of_ker_le (algebraMap K C.S) from Over.w C.θ,
        ← chart_comp, ← chart_comp]
      exact congrArg map_aeval_eq_zero_of_ker_le (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : Alg_100 →+* Ω) (P : WittCoordinateLift A (e.comp (algebraMap K Alg_100)))
      (w : C.S ⊗[K] Alg_100 →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.derivation_compatibility_of_realizations = map_aeval_eq_zero_of_ker_le z ≫ affine_lie_morphism_of_torsion_fixed C.θ → (maximal_valuation_difference.ext h e rfl rfl P).derivation_compatibility_of_realizations = map_aeval_eq_zero_of_ker_le w ≫ j ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h) (pullback.hom_ext ?_ ?_)
    · rw [maximal_valuation_difference.pullback_lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← chart_comp, h3]
      exact congrArg (map_aeval_eq_zero_of_ker_le · ≫ _) (RingHom.ext h1).symm
    · rw [maximal_valuation_difference.lift_comp_pullback_snd, Category.assoc, pullback.lift_snd, ← chart_comp]
      exact congrArg map_aeval_eq_zero_of_ker_le (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (map_aeval_eq_zero_of_ker_le (productMap ((Algebra.ofId K Alg_100).comp C.o) (AlgHom.id K Alg_100)).toRingHom ≫
      j ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id Alg_100) 0 _ ((Algebra.ofId K Alg_100).comp C.o).toRingHom (by simp) (by simp)
      (congrArg affine_lie_morphism_of_torsion_fixed C.gauge_eq_exp_sq_dist), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (WittCoordinateLift.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (map_aeval_eq_zero_of_ker_le e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    exists_uniform_section_coefficients (independent_sum_of_product_map C.o fun a => independent_sum_of_algebra_map (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K Alg_100), ?_⟩
  rintro e _ _ rfl rfl u v hu wed_100 z
  obtain ⟨L, M, l1, exists_square_decomposition_of_quartic, exi_119⟩ := hc _ _ u (differentiable_germ_of_uniformization hu)
  obtain rfl := hu.deriv.unique exists_square_decomposition_of_quartic
  obtain ⟨-, c2⟩ := abs_val_eq_one_of_valuation_eq_one exi_119
  obtain ⟨Z, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := C.eventually_chart_eq (differentiable_germ_of_uniformization hu)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ Y : _ → C.S ⊗[K] Alg_100 →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K Alg_100)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, map_zeta_ratio_inv_action x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_le_4472 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← mixed_anticommutator_eq_scaled_delta, ← y2 x, ← map_mul]
    simp
  have distinguished_value_2 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_le_4472] using (determinant_product_equations_of_fintype a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have frame_residual : Y 0 = e.comp (productMap ((Algebra.ofId K Alg_100).comp C.o) (AlgHom.id K Alg_100)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_le_4472, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_loc_9460 : ∀ᶠ x in 𝓝 0, (((maximal_valuation_difference.ext h e rfl rfl).comp u) x).derivation_compatibility_of_realizations = map_aeval_eq_zero_of_ker_le (Y x) ≫ j ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h :=
    unit_equation_ratio_height_le.mono fun x hx => key e _ _ _ (mixed_anticommutator_eq_scaled_delta x) (y2 x) hx
  have hw : DifferentiablePointGerm ((maximal_valuation_difference.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_differentiable_local_chart _ distinguished_value_2 (h_loc_9460.self_of_nhds ▸ hs) s
    exact ⟨(shifted_commutator_sandwich_eq_zero.and h_loc_9460).mono fun x hx => hx.2 ▸ hx.1,
      mul_106.congr_of_eventuallyEq (h_loc_9460.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.integral_of_derivation_valuation_bounds _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact wed_100.mem)).2.hasFDerivAt
  refine ((AnalyticGeometry.prime_specialization_of_uniformizer wed_100).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (unit_equation_ratio_height_le.mono fun x hx => by simp only [hx, C.eval_chart_coordinate])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_loc_9460.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y frame_residual y2 distinguished_value_2, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, mixed_anticommutator_eq_scaled_delta, ← k, SplitInvariantFrame.t]

theorem linear_map_of_spanning_kernel {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : TaylorCoefficient.stable_submodule u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end finite_place_sum.ThetaLevelHypotheses
