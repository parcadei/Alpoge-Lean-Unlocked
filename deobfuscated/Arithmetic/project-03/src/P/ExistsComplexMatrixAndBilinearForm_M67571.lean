import P.Core_M13217

namespace NumberFieldEmbeddings_1

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K PlaneCurveParametrizationData PlaneCurveParametrizationData.J PlaneCurveParametrizationData.J.Dua_101 finite_place_sum finite_place_sum.ControlledFiberMap
open GeometricMatrix (polynomial_sum_range_bound series_eval_pair_mem exists_subst_hom_preserving_constant)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : Equ_100} {e : Alg_100 →+* ℂ}

private theorem equivariant_period_evaluation {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : int_106.bou_100 (e '' K) →* Module.End ℤ A} (h : EquivariantPeriodMap Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω b)).im) ∧ Dua_101.Int j B ∧ IntegralFieldRealization j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : PeriodPairCorrespondence Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := SmoothMorphisms.exists_lattice_repr_of_mem (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (exists_kernel_vector_or_bounded_multiplier l) = 0 ↔ ‖P.symm (P (exists_kernel_vector_or_bounded_multiplier l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (polynomial_sum_range_bound g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (polynomial_sum_range_bound g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (series_eval_pair_mem i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, projection_sum_smul_eq_self hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have exi_136 {z a} : (z, a) ∈ G ↔ φ ⟨σ, projection_sum_smul_eq_self hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : ConjugatePeriodLattice Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_evaluation_scheme_both_ways h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_evaluation_scheme_both_ways h hσ a).1.elim fun a' k => ⟨P a', exi_136.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [exi_136, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [exi_136, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.integral_of_derivation_valuation_bounds ⟨σ, projection_sum_smul_eq_self hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, -, definable_formula_exists_arrays, eva_104⟩ := cg.exists_hermitian_quadratic_potential
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (weighted_product_bound H (P a) (P b)).im)
    (fun _ _ _ => by simp [weighted_product_bound, mulVec_add]) (fun _ _ _ => by simp [weighted_product_bound, mulVec_smul])
    (fun _ _ _ => by simp [weighted_product_bound]) fun _ _ _ => by simp [weighted_product_bound]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := definable_formula_exists_arrays 0 0 G.zero_mem
    exact (bihomogeneous_addition_of_orbit_approximation h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : Dua_101.Int j A := fun a ha b hb => (ThetaTransformationLaw.localized_indicator_weight_sub_eq aeval_mem_span_of_quotient_span lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (ThetaTransformationLaw.localized_indicator_weight_sub_eq aeval_mem_span_of_quotient_span lt t0).1, fun a b => hP ▸ rfl, int, integral_realization_of_pairing hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := eva_104 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨projection_sum_smul_eq_self hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def period_galois_compatibility {A : Abe_100 K} (j : V (Fin g) →+ BoundedCoefficientFamily A e) (γ : compatible_group_actions K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : PairedCoreHypotheses.TranslatedThresholdFamily A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → PairedCoreHypotheses.WittCoordinateLift.map A e rfl P = j a →
    PairedCoreHypotheses.WittCoordinateLift.map A e rfl Q = j b → PairedCoreHypotheses.WittCoordinateLift.map A e rfl (γ • P) = j a' → PairedCoreHypotheses.WittCoordinateLift.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem exists_complex_matrix_and_bilinear_form [NumberField K] {A : Abe_100 K} {j : V (Fin g) →+ BoundedCoefficientFamily A e} (t : PeriodUniformization A Ω j) (γ : compatible_group_actions K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω b)).im) ∧ Dua_101.Int j B ∧ period_galois_compatibility j γ σ fun a b => B a b) ∧
      ((∀ P : PairedCoreHypotheses.TranslatedThresholdFamily A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        period_galois_compatibility j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := PairedCoreHypotheses.WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl
  have inj : Function.Injective io := PairedCoreHypotheses.point_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : BoundedCoefficientFamily A e} (q : n • y = 0) : ∃ P, io P = y :=
    PairedCoreHypotheses.exists_lift_of_torsion (PairedCoreHypotheses.field_condition_of_nat_condition encard_ge_of_short_vector) rfl z q
  have fx (σ : int_106.bou_100 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : int_106.bou_100 (e '' K) →* Module.End ℤ (BoundedCoefficientFamily A e) :=
    { toFun σ := (exists_alg_equiv_of_fixed_values A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 (RingHom.id ℂ) ≫ P.derivation_compatibility_of_realizations = _
        simp [PairedCoreHypotheses.specMap_1])
      map_mul' σ τ := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.derivation_compatibility_of_realizations =
          PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 (τ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations
        simp [PairedCoreHypotheses.specMap_1]) }
  have admissible_polynomial_family_estimate (σ : int_106.bou_100 (e '' K)) (ν : compatible_group_actions K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := PairedCoreHypotheses.WittCoordinateLift.ext (by
    change PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 e ≫ _ =
      PairedCoreHypotheses.specMap_1 e ≫ PairedCoreHypotheses.specMap_1 (ν.1 : Alg_100 →+* Alg_100) ≫ _
    rw [← Category.assoc, ← Category.assoc, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2]
    congr 2
    exact RingHom.ext q)
  have ga : J.EquivariantPeriodMap Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.exists_theta_mem_mul_with_smul_identity _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := PairedCoreHypotheses.exists_nonzero_generic_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_compatible_action_of_fixes e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.height_bound_of_local_estimates (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extension e γ.1
  have exists_valuation_comparison_family : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : IntegralFieldRealization j φ B σ) : period_galois_compatibility j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨Dua_101.projection_sum_smul_eq_self exists_valuation_comparison_family, by rw [← ha, ← ha']; exact admissible_polynomial_family_estimate _ γ hσ P⟩ ⟨Dua_101.projection_sum_smul_eq_self exists_valuation_comparison_family, by rw [← hb, ← hb']; exact admissible_polynomial_family_estimate _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := equivariant_period_evaluation ga exists_valuation_comparison_family
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (bounded_parameter_extension ga ⟨σ, Dua_101.projection_sum_smul_eq_self exists_valuation_comparison_family⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, admissible_polynomial_family_estimate _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end NumberFieldEmbeddings_1
