import P.BoundedCentralizerWitness_M88254
import P.RelIndexBoundAndFiniteCover_M28266
import P.ExistsIntermediateFieldWithIndepGenera_M32777

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property.LocalArithmetic
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Gal_100 filtered_action_condition admissible_real_coordinates)

variable {D : IsHypersurfacePresentation} {p M N : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {𝔱 : RootCorootAxioms D.n}
theorem coprime_of_mem_filtered_action {n : ℕ} (hp : p.Prime) (h : N ∈ filtered_action_condition n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem scaled_denominators_of_eigenbasis {ι : Type} (b : Module.Basis ι ℂ (complex_coordinate_condition D.n ℂ)) {h} (a : h ∈ exists_uniform_bound_of_small_sq_integral 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    has_scaled_derivative_denominators 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem exists_field_hom_with_prime_kernel {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem exists_reduction_compatible_field (G : PairedRepresentationBounds m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), ReductionCompatible r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.linear_dependence_of_minpoly_degree_bound; exists_field_hom_with_prime_kernel (m.map_aeval_eq_zero_of_ker_le V ⊤)
theorem galois_orbit_change_level {h δ} (k : M ∣ N) (t : Gal_100 v 𝔱 N h δ) : Gal_100 v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem weight_splitting_after_extension (K : BoundedLieFiltration) [f : FiniteDimensional ℚ K] : holds_after_finite_extension fun p v => WeightFiltrationSplitting K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem orbit_approximation_even_scale (D : IsHypersurfacePresentation) : WeightedPullbackData D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem dynamical_setting_of_local_bounds (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (nb : mul_pair_matrix_eq_mul_single) (ta : number_field_absolute_value_condition_6) (div : tripotent_valuation_extension_condition) (tor : rational_box_arithmetic_condition) (gp : prime_power_residue_ring) (den : intermediate_field_polynomial_condition_5) (valuation_bound_of_integrality : mv_polynomial_valuation_criterion) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization)
    (inertia_action_of_finite_order : ValuationLinearAlgebra.admissible_weight.valuative_polynomial_condition) : DynamicalSetting_1 := by
  intro D 𝔱 ρ C M T o m on M0 lie_word_functional_list is
  obtain ⟨K, d, x, _, d0, base_bound_of_witness, tendsto_inv_pow_at_top_zero, h⟩ := integer_ring_criterion_of_saturation D 𝔱 ρ C M T o m on M0 lie_word_functional_list is
  have r' : m.cartier_image_condition Alg_100 x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, tendsto_inv_pow_at_top_zero i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 lie_word_functional_list is x base_bound_of_witness
  refine holds_after_finite_extension_mono (gp D 𝔱 ρ C M T o m on M0 lie_word_functional_list is) fun r _ hr gp => holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (weight_splitting_after_extension K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (analytic_parametrization_and (eventually_powers_mem_filtration D.n hr.pos) (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and (eventually_after_finite_extension h)
      (eventually_after_finite_extension (nb D 𝔱 ρ M M0 lie_word_functional_list on.2.1))) (analytic_parametrization_of_fin_condition gp)) (analytic_parametrization_and (analytic_parametrization_of_fin_condition (valuation_bound_of_integrality D C M T o m M0 lie_word_functional_list is)) (analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses D C M T o m M0 lie_word_functional_list is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, valuation_specialization_of_integral_generator, -, exists_integral_commutator_expansion, -⟩ Δ y transfer_invariant_valuation_predicate filtered_coefficient_height_estimate exists_specialization_aeval_ne_zero
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (scaled_denominators_of_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := exists_reduction_compatible_field G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have reindex_sigma_of_admissible : ∀ j, reindex_sigma_of_admissible m m (δ j)⁻¹ ≤ p + 1 := fun j => (characters_agree_on_domain.rel_index_bound_and_finite_cover hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (orbit_approximation_even_scale D) (mul_one _)
      (Commute.one_left _) (galois_orbit_change_level (by simp) (h' j)))
  have cr : ∀ j, ValuationPullbackBounds m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, exists_square_decomposition_of_quartic, exi_119, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := ne_zero_of_order_eq_one m (δ j • x)
    have q := eval_chart_coordinate (m := m) t (δ j • x) i
    have q' := eval_chart_coordinate (m := m) (s j) (δ j • x) i
    rw [exi_119] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, reindex_sigma_of_admissible j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation exists_square_decomposition_of_quartic⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← eval_action]
    exact div_mem (r' _) (exists_intermediate_field_with_indep_generators r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ transfer_invariant_valuation_predicate fun j => ⟨galois_orbit_change_level (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have exi_145 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((transfer_invariant_valuation_predicate η).1 (le a)).1
    refine valuation_specialization_of_integral_generator (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_of_mem_filtered_action hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (exists_integral_commutator_expansion x').2 (exists_finite_valuation_cover_2 cp x')) g reindex_sigma_of_admissible fun j => ⟨(l j).1, inertia_action_of_finite_order T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (base_bound_of_witness.trans filtered_coefficient_height_estimate.symm)
  refine fun a va => exi_145 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, exists_normalized_scalar pt exists_specialization_aeval_ne_zero])
  rwa [T.adjoint_commutator_estimate, mul_smul, inv_smul_smul] at this

end finite_scale_index.valued_number_field_extension_property.LocalArithmetic
