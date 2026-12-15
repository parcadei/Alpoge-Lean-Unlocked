import P.PrimeSpecializationOfUniformizer_M72959
import P.PrimeQuotientSubstitutionRelations_M39144

namespace PairedCoreHypotheses.AnalyticGeometry

open int_106 Filter Topology CategoryTheory AlgebraicGeometry EffectiveFaltings_1 GeometricLimits MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_surjective_lift_discrete_kernel {F : Type} [Field F] {n : ℕ} {A : Abe_100 F} (C : SplitInvariantFrame A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ WittCoordinateLift A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).derivation_compatibility_of_realizations ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).derivation_compatibility_of_realizations W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, sum_range_double_even_odd⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = trdeg_of_independent_coordinate_polynomials o ≫ C.θ := by rw [sum_range_double_even_odd, computable_valuation_bound, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := exists_etale_coordinate_chart (n := n) o
  have exi_122 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have evr_100 : e₀.symm 0 = o := by rw [← exi_122, e₀.left_inv a1]
  obtain ⟨e, e1, e2, spe_100⟩ : ∃ e : OpenPartialHomeomorph (scheme_over_field F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (trdeg_of_independent_coordinate_polynomials w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = trdeg_of_independent_coordinate_polynomials (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (open_embedding_of_complex_points C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (open_embedding_of_complex_points C.θ), fun _ => rfl⟩
  have ana_103 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : scheme_over_field F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      trdeg_of_independent_coordinate_polynomials (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (trdeg_of_independent_coordinate_polynomials (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z int_109 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := exists_column_choice_for_det_product C.θ h (congrArg affine_lie_morphism_of_torsion_fixed (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((int_109 (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((int_109 f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(int_109 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : AnalyticGroupCoordinatesAtOne e := ⟨e1, by rw [ho, e2, exi_122], by
    simp only [spe_100, tensor_product_point_formula]
    refine ana_103 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← tensor_product_point_formula, Prod.fst_zero, Prod.snd_zero, evr_100, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := exists_finite_valuation_cover (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := GeometricLimits.prime_specialization_of_uniformizer A
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, -⟩ := exists_chart_of_divisible_group hc hd
  have scaled_product_le : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [mul_106]; exact (a3 a).differentiableAt)
      ad_mul_vec_eq_inclusion_mul_ad_mul_projection.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ affine_lie_morphism_of_torsion_fixed (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ affine_lie_morphism_of_torsion_fixed (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (affine_lie_morphism_of_torsion_fixed (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := exists_valuation_factorization (u z).toMul
    have height_aeval_le : ∀ᶠ x in 𝓝 0, affine_lie_morphism_of_torsion_fixed (u (z + x)).toMul = map_aeval_eq_zero_of_ker_le (productMap w (e₀.symm (k x))).toRingHom ≫
        affine_lie_morphism_of_torsion_fixed ((trdeg_of_independent_coordinate_polynomials includeLeft ≫ κ) * (trdeg_of_independent_coordinate_polynomials includeRight ≫ C.θ)) := shifted_commutator_sandwich_eq_zero.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, spe_100, tensor_product_point_formula]; rfl
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_differentiable_local_chart (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (scaled_product_le b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← height_aeval_le.self_of_nhds, add_zero]; exact hz) s
    have tendsto_padic_of_pow_dvd_sub : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendsto_padic_of_pow_dvd_sub.eventually (height_aeval_le.and bracket_quadratic_form_le)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ definable_formula_exists_arrays)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendsto_padic_of_pow_dvd_sub.eventually height_aeval_le).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, key⟩

end PairedCoreHypotheses.AnalyticGeometry
