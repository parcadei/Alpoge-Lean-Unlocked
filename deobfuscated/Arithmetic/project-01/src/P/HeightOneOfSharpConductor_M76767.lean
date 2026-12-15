import P.ExistsRescaledParameterBounds_M70816
import P.AevalPreservesCongruence_M66281
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain SmoothHypersurfaces_1 Module ProjectiveVarieties_1.B
open ProjectiveFinitePlaces in
theorem height_one_of_sharp_conductor : SharpConductorHypotheses → polynomial_family_with_valuation_bounds := by
  classical
  intro o
  have k := o.toReductionAndAtlasHypotheses.toRadicalModuleHypotheses.toRadicalIdealCriteria
  obtain ⟨HasBoundedRelationComplexity, continuous_dbar_norm_sq_sum, pow_100⟩ := o.valuation_submodule_of_reduction
  obtain ⟨cf, c₁, g1⟩ := o.height_one_condition_1
  have ad := fun f g a b => ((o.primitive_recursive f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ continuous_dbar_norm_sq_sum ((o.primitive_recursive _ _).2 (Computable.const 2) ((o.primitive_recursive _ _).2 (ad _ _ continuous_dbar_norm_sq_sum (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, tot_100, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (HasBoundedRelationComplexity σ + 2 * (HasBoundedRelationComplexity σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, tot_100, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨cont_diff_at_smul_fderiv_apply, cut, gt, red⟩ := hI
  obtain ⟨cartan_type_d_apply, pow_100⟩ := pow_100 σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize HasBoundedRelationComplexity σ = D at cartan_type_d_apply pow_100 hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have exists_uniform_valuation_bound_of_is_algebraic := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := ArithmeticPolynomials_9.isi_100 S
  obtain ⟨ist_101, ite_101⟩ := o.height_one_condition_4.2 K
  have m₀ : IntegralProjectiveFamily n d 0 0 I := ⟨cut, cont_diff_at_smul_fderiv_apply.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (cont_diff_at_smul_fderiv_apply.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.exists_bihomogeneous_coordinates N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans cartan_type_d_apply)
  obtain ⟨q, F, hF⟩ := pro_100 I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := eventually_mem_span_over_subring k a (recover_ideal_from_homogeneous_generators k o.local_ratio_and_ne_zero m₁ a fun f p => frobenius_semilinear_generation ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := ArithmeticPolynomials_9.exists_common_exceptional_integer T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := pro_100 ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (pow_100 N n d 0 0 K _ _ hσ ((k.ideal_field_of_smooth_hypersurface N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g def_101 ist_100 using ch
  obtain ⟨γ, t, t0, tendsto_coeff_sum_smul, ht⟩ := g1 S₀ g def_101
  obtain ⟨G, hG⟩ := binary_cubic_covariant.exists_integer_basis_of_coeff_bound (D := D) (c := c') ((Nat.mul_le_mul_left 2 exists_uniform_valuation_bound_of_is_algebraic).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have sum_vanishes_iff_on_uniqueness_sets := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.ideal_field_of_smooth_hypersurface N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := recover_ideal_from_homogeneous_generators k o.local_ratio_and_ne_zero m₂ (G := eval_eq_zero_of_aeval_eq_zero_of_indep (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, sum_vanishes_iff_on_uniqueness_sets x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (frobenius_semilinear_generation ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, compatible_lift_of_unit_eval, total_degree_aeval_le_sq, ge⟩ := o.finite_prime_condition_9 N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, tendsto_coeff_sum_smul.trans ((o.log_exp_condition c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, compatible_lift_of_unit_eval, total_degree_aeval_le_sq, ge, gt R _ (admissible_weight_valuation_bound_1 k e compatible_lift_of_unit_eval)⟩, fun O u => ?_⟩
  obtain ⟨p1, projection_eq_of_bracket_eq_zero⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.finrank_add_one_of_cyclic_ker k (D := D) (I := move γ I) ?_ fun f h => frobenius_semilinear_generation ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := ist_101 O
  · exact (hT _ fun x _ => sum_vanishes_iff_on_uniqueness_sets x).aeval_preserves_congruence k fun _ _ => ⟨sum_vanishes_iff_on_uniqueness_sets _, sum_vanishes_iff_on_uniqueness_sets _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (ist_100 v fun m => ite_101 S v m projection_eq_of_bracket_eq_zero).aeval_preserves_congruence k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact ArithmeticPolynomials_9.compressed_linear_combination _ p1 (mm _ (ht v i j).2)
end ProjectiveVarieties_1.C
