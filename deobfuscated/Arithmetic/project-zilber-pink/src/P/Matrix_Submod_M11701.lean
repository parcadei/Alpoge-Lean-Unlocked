import P.AdjointSubEqSmulImaginaryUnit_M93804
import P.IntegralBaseOfPositiveLevel_M95768

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield
open Matrix Set finite_scale_index.L finite_scale_index.fib_100

theorem top : polynomial_filtration_condition_2 := fun em mul_le_small_rpow hu norm_lt_one_of_trace_bounds measure_estimate_of_continuous_graph ne h => ⟨ne, fun S D ℓ _ y m => by
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := (h S).1 D ℓ y m
  refine ⟨(g2 1 one_pos).imp fun s d σ f => ?_, fun s => ?_⟩
  · obtain ⟨u, a, -⟩ := d σ f
    obtain ⟨⟨g, b, -⟩, c⟩ := g1 σ u a
    refine ⟨g, ⟨u, a, b⟩, fun g' ⟨u', a', b'⟩ => ?_⟩
    have := padic_limit_eq_of_congruent (A := 1) (B := 1) b b' fun N q => by rw [mul_one, one_mul]; exact is_symm_congr (c u' a' N q)
    rwa [frobenius_lift_one, mul_one, one_mul] at this
  obtain ⟨H, e, p⟩ := lift_compatibility_of_intertwining s
  obtain ⟨j, i⟩ := em ℓ
  have pa := (h S).2 D ℓ y m j i s
  rw [show {b : complex_coordinate_condition D.n ℚ | ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field b = 0} = D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) from Set.ext fun _ => (fib_100.descends_to_subfield.mem_iff_centralizes m).symm]
  rw [e] at pa ⊢
  choose 𝔥 h1 h2 using fun g : {g ∈ H | Isr_100 ℓ 2 (g - 1)} => hu _ D.L (g.1.map j)
    ⟨(p _ g.2.1).1.1.map j.mapMatrix, map_ad_intertwining j (p _ g.2.1).1.2⟩ (mul_le_small_rpow ℓ j _ _ g.2.2)
  have st : ∀ W, UniformTestBounds (⋃ g, 𝔥 g) W ↔ UniformTestBounds ((·.map j) '' {g ∈ H | Isr_100 ℓ 2 (g - 1)}) W := fun W =>
    ⟨fun a => forall_mem_image.2 fun g u => (h2 ⟨g, u⟩ W).1 (fun x t => a x (mem_iUnion.2 ⟨_, t⟩)) _ rfl,
      fun a x t => (mem_iUnion.1 t).elim fun g t => (h2 g W).2 (fun _ o => a _ ⟨g, g.2, o.symm⟩) x t⟩
  have fx : ∀ a : complex_coordinate_condition D.n ℚ_[ℓ], (∀ g ∈ H, g *ᵥ a = a) → ∀ x ∈ ⋃ g, 𝔥 g, x *ᵥ (j ∘ a) = 0 := fun a f x t => (mem_iUnion.1 t).elim fun g t =>
    (h1 g x t).2 _ ((map_matrix_mul_vec_1 j _ a).symm.trans (congrArg _ (f _ g.2.1)))
  have hd := fun b (u : b ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) g w => (p g w).2.2.2 b ((fib_100.descends_to_subfield.mem_iff_centralizes m).1 u)
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : (fun x : complex_coordinate_condition D.n ℚ => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = fun x i => (x i : ℂ) := funext fun x => funext fun i => Complex.ofReal_ratCast (x i)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := norm_lt_one_of_trace_bounds D y m (⋃ g, 𝔥 g) (fun x t => ⟨(mem_iUnion.1 t).elim fun g t => (h1 g x t).1,
    (Submodule.span_le (p := LinearMap.ker x.mulVecLin)).2 (forall_mem_image.2 fun b u => (congrArg (x *ᵥ ·)
      ((congrFun prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b).trans (funext fun i => (map_ratCast j (b i)).symm))).trans (fx _ (hd b u) x t))⟩) fun T P a f =>
    pa T P a fun g u d => a.adjoint_sub_eq_smul_imaginary_unit.2 (fun k => (st _).1 (a.adjoint_sub_eq_smul_imaginary_unit.1 f k)) _ ⟨g, ⟨u, d⟩, rfl⟩
  refine ⟨fun a => ⟨fun f => mem_rat_span_iff_forall_linear.2 fun ψ => ?_, fun u g w => (Submodule.span_le (p := LinearMap.eqLocus g.mulVecLin .id)).2
    (forall_mem_image.2 fun b t => hd b t g w) u⟩, measure_estimate_of_continuous_graph ℓ j _ H (fun g w => ⟨(p g w).2.1, (p g w).2.2.1⟩) fun W a =>
      (mul_106 W ((st W).2 a)).imp fun W' b => ⟨b.1, (st W').1 b.2⟩⟩
  obtain ⟨r, t⟩ := j.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have := shifted_commutator_sandwich_eq_zero _ (fx a f)
  rw [exists_uniform_bound_of_small_sq_integral, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] at this
  exact (congrArg (· ∈ _) (funext fun i => congrArg ψ (LinearMap.congr_fun t (a i)))).mp (mem_rat_span_iff_forall_linear.1 this (ψ ∘ₗ r))⟩

end finite_scale_index.cross_ratios_in_subfield
