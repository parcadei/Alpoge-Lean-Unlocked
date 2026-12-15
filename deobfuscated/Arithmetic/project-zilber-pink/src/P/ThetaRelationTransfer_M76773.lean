import P.ExistsFractionOfAdjoinEq_M20963

set_option autoImplicit false
open PolynomialMethods.FiniteCoordinates (bounded_range_condition is_compatible_lie_extension add_le_pow_add_succ mul_le_pow_add_of_le_pow_3 pow_le_pow_mul_of_le_pow coordinate_field_condition_var centralizer_commute_image)
variable {R₀ : ℕ} (B₀ : PolynomialMethods.ContainsSpecialLinear_1 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.LocalSubgroupData
open Matrix BinaryPolynomial_1
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal PlaceSpecialization)
variable {g l : ℕ} [Fact l.Prime]
theorem finite_coordinate_range_bound_1 (l1 : SiegelGeometry.coefficientNorm_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (r1 : prime_matrix_condition_26) (D : IsHypersurfacePresentation) {g : ℕ} (io : Fintype.card (power_series_order_ideal g) ≤ R₀) :
    bounded_range_condition 9 R₀ (PolynomialMethods.FiniteCoordinates.prime_matrix_specialization D g) := ⟨(Fintype.card (power_series_order_ideal g)).factorial, (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, is_compatible_lie_extension, o⟩ := exists_uniform_lattice_bound_1 u.re.1.1.2.1 ((lie_normalizer_reduction_1 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (power_series_order_ideal g)).factorial_pos
  generalize (Fintype.card (power_series_order_ideal g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (IndependentResidueFamily U ρ i m l), (N : ℚ_[l]) • x ∈ padic_matrix_subring l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (IndependentResidueFamily U ρ i m l ∪ padic_matrix_set_transform (IndependentResidueFamily U ρ i m l)), bounded_complexity_polynomial_locus s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := exists_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd is_compatible_lie_extension.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := LocalMatrixAlgebraData.compare_compatible_matrix_images ⟨e, by rw [z.integral_and_residue_independent m l m0]; exact ⟨_, _, d.eval_eq_zero_of_aeval_eq_zero_of_indep⟩, s, fun x h => by
      have := factor_quotient_derivative (inv_cast_mem_padic_integers_of_coprime c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_common_integral_basis (fun l _ => Submonoid.closure (IndependentResidueFamily U ρ i m l ∪ {x ∈ padic_matrix_set_transform (IndependentResidueFamily U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) is_compatible_lie_extension) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact factor_quotient_derivative (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact factor_quotient_derivative (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := exists_natural_matrix_embedding map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have c := (l1 g).1 τ u.re.2.1
  have p : IntegralFieldRealization y U ρ i (J (Fin g) ℚ) (SiegelGeometry.complex_of_rooted_direction_system τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [map_symplectic_form_1]; exact c.2.2.1, fun x h => (tendsto_inv_pow_at_top_zero D g U ρ y τ u.re x h).2⟩, u.un, u.complex_of_rooted_direction_system⟩
  obtain ⟨τ', -, u'⟩ := p.exists_period_isogeny_data E
  have q : ∀ (l : ℕ) [Fact l.Prime], IndependentResidueFamily U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' IndependentResidueFamily U ρ i m l :=
    fun l _ => chart_map_eq_image (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ IndependentResidueFamily U ρ i m l, coefficient_bound_of_algebraic_independence x = -x := fun l _ x h =>
    place_specialization_iff_neg.1 (specialization_of_mem_chart u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := unit_equation_ratio_height_le l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← coefficient_bound_of_algebraic_independence, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := padic_transform_image_mem _ (E.inj _) h
    exact e _ _ x (unit_equation_ratio_height_le l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (unit_equation_ratio_height_le l _ (Submonoid.subset_closure (.inr ⟨padic_transform_mem (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (map_mod_principal ℂ A) (by rw [← E.map]; exact n))⟩
end finite_scale_index.ClosedProjectiveEmbedding.LocalSubgroupData
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1 Polynomial
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {c c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}
theorem finite_coordinate_continuity (finite_evaluation_model : period_lattice_shift_condition) (D : IsHypersurfacePresentation) {g : ℕ} (io : Fintype.card (power_series_order_ideal g) ≤ R₀) : bounded_range_condition 8 R₀ (PolynomialMethods.FiniteCoordinates.absolute_height D g) :=
  ⟨((Fintype.card (power_series_order_ideal g) + 1) ^ Fintype.card (power_series_order_ideal g) ^ 2) ^ Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y U ρ τ i h z => by
  choose α hα using algebraic_adjoin_of_dimension_gap finite_evaluation_model h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((local_transform_compatibility U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (local_transform_compatibility U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : local_transform_compatibility U ρ i}, x ∈ Subalgebra.center ℚ (local_transform_compatibility U ρ i) ↔ ∀ a ∈ local_transform_compatibility U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := exists_injective_labeling_on_growth_set (iterate_growth_pi fun p : power_series_order_ideal g × power_series_order_ideal g => growth_bounds_of_inj_on (T := fun x : local_transform_compatibility U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (integral_family_over_fraction_field (S := (fun x => skew_adjoint_of_hermitian_contraction ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (power_series_order_ideal g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (skew_adjoint_of_hermitian_contraction ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff modulus_inj] at n
        exact congrArg _ (sub_eq_zero.1 (d.faithful_killing_representation (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((skew_adjoint_of_hermitian_contraction ℂ).toRatAlgHom.comp (local_transform_compatibility U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => skew_adjoint_of_hermitian_contraction ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (modulus_inj e))
  have mem := fun c (p : power_series_order_ideal g × power_series_order_ideal g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (local_transform_compatibility U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (local_transform_compatibility U ρ i).toSubmodule)
    ((local_transform_compatibility U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : local_transform_compatibility U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, power_growth_estimate_of_le_pow⟩ := d.exists_unit_intertwiner_2 F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (intertwine_conj_iff _ _ _ _ _).2 (centralizer_elements_commute n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (intertwine_conj_iff _ _ _ _ _).2 ((power_growth_estimate_of_le_pow _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1 Polynomial
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {c c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}
theorem coordinate_bound_of_coefficient_norm (l1 : SiegelGeometry.coefficientNorm_1) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (r1 : prime_matrix_condition_26) (finite_evaluation_model : period_lattice_shift_condition) (D : IsHypersurfacePresentation) {g : ℕ} (io : Fintype.card (power_series_order_ideal g) ≤ R₀) :
    bounded_range_condition 9 R₀ (PolynomialMethods.FiniteCoordinates.absolute_value_field_data D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := finite_coordinate_continuity B₀ finite_evaluation_model D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (power_series_order_ideal g) ^ 2 + 1), (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (power_series_order_ideal g) ^ 2 + 1)) (R := fun c₁ c₂ : RationalAndLocalMatrixData y U ρ i => ∀ φ, intertwiner_subalgebra c₁ c₂ φ →
      skew_adjoint_of_hermitian_contraction ℝ φ * complex_of_rooted_direction_system c₁.τ = complex_of_rooted_direction_system c₂.τ * skew_adjoint_of_hermitian_contraction ℝ φ) exists_unit_intertwiner_1 fun o => by
    let T := fun j : upper_half_plane_relation g ℝ => j * j = -1 ∧ intertwiner_subalgebra o o (j - complex_of_rooted_direction_system o.τ) ∧
      ∀ b ∈ matrix_radius_condition U ρ i, skew_adjoint_of_hermitian_contraction ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * skew_adjoint_of_hermitian_contraction ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using intertwiner_subalgebra.conjugate_commutation_criterion z (PeriodIsogenyData.mem_period_index_set h) ((differential_subsystem_condition o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := exists_injective_labeling_on_growth_set (growth_bounds_of_inj_on (T := T) (integral_family_over_fraction_field (S := complexify_matrix_1 '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) complexify_matrix_1) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff complexify_matrix_injective] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) complexify_matrix_1 (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => complexify_matrix_injective e)
    choose! u hu using fun c (p : ∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra o c φ.1) => show ∃ u : (upper_half_plane_relation g ℝ)ˣ, intertwiner_subalgebra o c u.1 from
      p.elim fun φ p => ⟨Units.map (skew_adjoint_of_hermitian_contraction (ι := power_series_order_ideal g) ℝ).toMonoidHom φ, p.skew_adjoint_of_hermitian_contraction ℝ⟩
    have t : ∀ c, (∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra o c φ.1) → T ((u c)⁻¹.1 * complex_of_rooted_direction_system c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).exi_104.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨span_cast_le.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (complex_of_rooted_direction_system _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := span_cast_le.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (tendsto_inv_pow_at_top_zero _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.ad_mem_of_mem_derivation_residue c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (tendsto_inv_pow_at_top_zero _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (matrix_lattice_of_coprime_level _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * complex_of_rooted_direction_system c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := intertwiner_subalgebra.conjugate_commutation_criterion z (PeriodIsogenyData.mem_period_index_set h) (((hu _ q).exi_104.mul (s.skew_adjoint_of_hermitian_contraction ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (intertwine_conj_iff (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.PolynomialContinuity_3
open Matrix BinaryPolynomial_1 Topology
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ} {c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : upper_half_plane_relation g ℚ_[l]}
variable (u : PeriodIsogenyData y U ρ τ i) (z : HermitianLieRepresentation U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem bounded_range_of_theta_integral (sum_mul_vec_smul : prime_matrix_condition_26) (derivation_of_leibniz_1 : theta_integrality_condition) (height_data_reindex : valuation_conditions_comap_iff) (D : IsHypersurfacePresentation) {g : ℕ} (io : Fintype.card (power_series_order_ideal g) ≤ R₀) : bounded_range_condition 9 R₀ (PolynomialMethods.FiniteCoordinates.local_field_data D g) :=
  ⟨Fintype.card (Fin (Fintype.card (power_series_order_ideal g)) → Fin (Fintype.card (power_series_order_ideal g) + 1)) + Fintype.card (power_series_order_ideal g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y U ρ τ i m M G l _ exists_uniform_length_of_degree_growth => by
  have u := G.un
  have z := (sum_mul_vec_smul D g).choose_spec y U ρ τ i u
  have e := z.integral_and_residue_independent m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := exists_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l))
  have L : LocalMatrixAlgebraData (IndependentResidueFamily U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.eval_eq_zero_of_aeval_eq_zero_of_indep⟩, 0, fun o k =>
    coordinate_set_estimate.2 ((Submonoid.closure_le (S := (padic_matrix_subring l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r matrix_reduction_of_auxiliary_bounds c₁ c₂ T φ ⟨χ, a, b, b'⟩ dou_100 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.exists_multiple_of_eigenvalue_mem
    let S : Setoid (RationalAndLocalMatrixData y U ρ i) := ⟨fun c c' => ∃ χ : (upper_half_plane_relation g ℚ_[l])ˣ, intertwiner_subalgebra c c' χ.1, fun _ => ⟨1, identity_intertwines⟩, fun ⟨_, h⟩ => ⟨_, inverse_intertwines_1 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, intertwine_mul h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (skew_adjoint_of_hermitian_contraction ℚ_[l]).toMonoidHom φ, intertwiner_subalgebra_base_change k⟩] at h₁ h
    obtain ⟨a, map_tensor_action_1, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (sum_sq_norm_inner_matrix_mul_vec_eq u z G.pos (hχ c₂)) (sum_sq_norm_inner_matrix_mul_vec_eq u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth k₂)) (c₂.int l).1.2⟩
    convert intertwine_mul (intertwine_mul (inverse_intertwines_1 h₁) (hχ c₂)) (up ((local_intertwiner_mem (c₁ := c₂) u z G.pos).1 map_tensor_action_1)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have homogeneous_relation_matrix := (local_intertwiner_mem u z G.pos).2 (exi_145 (intertwine_mul (intertwiner_subalgebra_base_change pr.1) (inverse_intertwines_1 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.exists_dual_coordinate_expansion (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth) homogeneous_relation_matrix (fun v mv exists_uniform_adjoint_residual_bound => by
    have := proj_comp_smul_add pr (intertwine_mul (inverse_intertwines_1 a) (up ((local_intertwiner_mem (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem exists_uniform_adjoint_residual_bound (c₁.int l).1.2)) b') (dou_100.pow_mul_mem_of_span_mul_le _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at homogeneous_relation_matrix n ⊢
    obtain ⟨P⟩ := (height_data_reindex l).1
    have c : Continuous fun x : upper_half_plane_relation g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := exists_rational_linear_approximation (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := linear_projection_preserves_matrix_condition (e ▸ homogeneous_relation_matrix) f
    have m₁ := e ▸ scalar_extension_preserves_matrix_condition (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.derivation_of_leibniz_1 (G.reduction_of_canonical_height_hypotheses l exists_uniform_length_of_degree_growth) P j m₁ n₀ fun a k a0 => by
      rw [show (skew_adjoint_of_hermitian_contraction ℚ_[l] (x.map f)).map P.j = skew_adjoint_of_hermitian_contraction ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine derivation_of_leibniz_1 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (matrix_reduction_of_auxiliary_bounds _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := exists_trace_valuation_shift (I.pm j)
    refine ⟨t, (q t _ homogeneous_relation_matrix.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (power_series_order_ideal g))
    (Fintype.card (Fin (Fintype.card (power_series_order_ideal g)) → Fin (Fintype.card (power_series_order_ideal g) + 1))))
  convert factor_quotient_derivative (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [rational_matrix_lift_nat_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end finite_scale_index.ClosedProjectiveEmbedding.PolynomialContinuity_3
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.valuation_normalization_condition
open Matrix finite_scale_index.L BinaryPolynomial_1
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem theta_relation_transfer_1 (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (l1 : SiegelGeometry.coefficientNorm_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (r1 : prime_matrix_condition_26) (D : IsHypersurfacePresentation) {g : ℕ}
    (io : Fintype.card (power_series_order_ideal g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ R₀) : bounded_range_condition 20 R₀ (PolynomialMethods.FiniteCoordinates.finite_index_family_5 D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨tot_100 D.n (Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) + Fintype.card (power_series_order_ideal g) ^ 2 * (Fintype.card (power_series_order_ideal g)).factorial + 2 +
    (scaled_mul_mem_filtration D.L ℤ).det.natAbs, by
      rw [tot_100, extension_test_set, extension_test_set, Fintype.card_prod]; exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y U ρ τ i m M N h exi_145 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ lie_functional_bound l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    inv_nat_mem_of_not_dvd fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @mat_110 (power_series_order_ideal g) _ _ D y U (lie_functional_bound l) (fun c => analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2) count_le_succ_height_mul_pi lie_normalizer_reduction_1 h.un.re.1 N exi_145 (inv_nat_mem_of_not_dvd fun d => n (d.mul_left _))
    (PolynomialMethods.FiniteCoordinates.det_pairing_change_frame (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (lie_representation_of_not_dvd l1 tendsto_inv_pow_at_top_zero h nm) (lie_representation_of_not_dvd l1 tendsto_inv_pow_at_top_zero h nm)
  obtain ⟨π, q⟩ := hf (exists_nonzero_twisted_power_sum l1 tendsto_inv_pow_at_top_zero h nm c₁) (exists_nonzero_twisted_power_sum l1 tendsto_inv_pow_at_top_zero h nm c₂)
  obtain ⟨b, b', d, bi⟩ := valuation_comparison_of_linear_forms (Γ := lie_functional_bound l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).power_bounds_of_rank_le p
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := trace_dual_frame_bound d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q T
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := mul_volume_ball_le_lintegral_of_circle_average d twm_100 analytic_tensor_entry invariant_period_coefficient c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => map_ring_bifiltration_exp_mul_exp _ _ (definable_formula_exists_arrays x e) (fun a o => adjoint_commutator_estimate c₁ o e) fun a o => adjoint_commutator_estimate c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (eva_104 ψ k.1)⟩, ?_⟩
  have t : T ∈ (lie_functional_bound l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (lie_functional_bound l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (lie_functional_bound l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (exists_common_pullback_ring c₂ (d.m' j).1 (bi j).1) (bracket_quadratic_form_le t))
      (exists_common_pullback_ring c₁ (Subalgebra.mul_mem _ (d.m' j).2 twm_100) (Subring.mul_mem _ (bi j).2 tez_100))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end finite_scale_index.ClosedProjectiveEmbedding.valuation_normalization_condition
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1 Polynomial
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {c c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}
theorem finite_coordinate_extension_1 (l1 : SiegelGeometry.coefficientNorm_1) (integral_projection_criterion : theta_prime_valuation_condition) (r1 : prime_matrix_condition_26) (mem_subfield_of_algebraic_sequence : prime_matrix_congruence) {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {g G : ℕ} (hG : 4 * Fintype.card (power_series_order_ideal g) = G) (g₀ : G ≤ R₀)
    (admissible_polynomial_family_estimate : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.prime_matrix_specialization D g)) (gp : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.finite_index_family_5 D G)) (is : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.absolute_value_field_data D G)) (bp : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.local_field_data D G))
    (exists_alg_equiv_of_fixed_values : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.intertwiner_condition S D G)) (matrix_reduction_of_auxiliary_bounds : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.polynomial_evaluation_hypothesis_2 G)) (fl : is_compatible_lie_extension R₀ (PolynomialMethods.FiniteCoordinates.absolute_value_field G)) : bounded_range_condition 20 R₀ (PolynomialMethods.FiniteCoordinates.subfield_absolute_value S D g) := by
  classical
  obtain ⟨m, m₀, admissible_polynomial_family_estimate⟩ := admissible_polynomial_family_estimate
  dsimp only [PolynomialMethods.FiniteCoordinates.prime_matrix_specialization, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares] at admissible_polynomial_family_estimate
  rw [hG] at admissible_polynomial_family_estimate
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, exists_alg_equiv_of_fixed_values⟩ := exists_alg_equiv_of_fixed_values
  obtain ⟨e, e₀, matrix_reduction_of_auxiliary_bounds⟩ := matrix_reduction_of_auxiliary_bounds
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), fun y k U N ρ τ i r hk un cr exi_145 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := admissible_polynomial_family_estimate y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) exi_145.1
  obtain ⟨ρ, τ, i, h, h_loc_1415⟩ := admissible_polynomial_family_estimate y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, exists_alg_equiv_of_fixed_values⟩ := exists_alg_equiv_of_fixed_values y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk definable_formula_exists_arrays
  obtain ⟨T, t1, t2⟩ := lie_102 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : SiegelGeometry.GermExpressionBound G, SiegelGeometry.arithmeticAction_1 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (matrix_reduction_of_auxiliary_bounds _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_le_3050⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨differential_subsystem_condition c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_le_3050, fun T complex_phase_1 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h exi_145 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 bracket_quadratic_form_le) T complex_phase_1
          refine ⟨φ, p.1, integral_of_padic_integral fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((mem_subfield_of_algebraic_sequence D G).choose_spec y U ρ τ i h.un r (h_loc_1415 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) complex_phase_1 p) fun v => ?_, fun ψ v => p.2 _ (intertwiner_subalgebra.coefficient_bound_of_algebraic_independence z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h exi_145 c₁ c₂ l v T complex_phase_1
          have o : intertwiner_subalgebra c₁ c₂ (φ - φ') := (differential_subsystem_condition c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (modulus_inj ((eq_zero_of_adjoint_trace_zero ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (transpose_period_matrix_intertwining l1 c₁.re.2.1 c₂.re.2.1 (h_le_3050 _ o)) (by
              rw [← algebraic_independence_bound, ← map_mul, trace_rat_cast_matrix, mul_sub, trace_sub, p.2 _ (o.coefficient_bound_of_algebraic_independence z), p'.2 _ (o.coefficient_bound_of_algebraic_independence z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), rational_matrix_lift_nat_smul, Rat.cast_natCast]
          exact factor_quotient_derivative (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := fl k₁ τ T mul_106 fun σ s => by
    obtain ⟨x, v, w⟩ := exists_alg_equiv_of_fixed_values σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, shifted_commutator_sandwich_eq_zero.trans derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound.trans ?_, fun x p => ?_,
    fun σ u s w => (coordinate_ratio_bound σ s).imp fun v p => ⟨p.1, p.2, integral_projection_criterion S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (integral_of_padic_integral fun l _ => ?_).ex
    rw [rational_matrix_lift_nat_smul, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact factor_quotient_derivative (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (matrix_extension_rat_cast ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' exi_145.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end finite_scale_index.ClosedProjectiveEmbedding
end
end
