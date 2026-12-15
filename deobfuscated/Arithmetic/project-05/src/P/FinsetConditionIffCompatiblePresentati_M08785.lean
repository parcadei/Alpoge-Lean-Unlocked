import P.TorusApproximationOfLinearMaps_M16564
import P.FactorialDegreeIntegralBound_M24114
import P.RelationWitnessLevelComparison_M38201
import P.EqOfIsomorphicCompatiblePresentations_M53823
import P.UniformizationKernelComparison_M60709
import P.ExistsPosNatNormNeOneAndLogEq_M46351
import P.MatrixFamilyBoundValid_M30736

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open denominator_number_field_valuation_condition Finset Module

variable {n : ℕ} {K : faltings_data} {β : Basis (Fin n) ℚ K}

theorem finset_condition_iff_compatible_presentation {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (GradedCoefficientSystem f)} {κ : Fin n →
    GradedCoefficientSystem f}
    {L : Finset (ValuedLinearData n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : AbelianVariety_2 K,
      CompatiblePolynomialPresentation (x.2.2.relative_differential_annulus_bound β) A →
      (specialization_criterion Z κ q d x y ↔ CompatiblePolynomialPresentation (y.2.2.relative_differential_annulus_bound β) A)) (A : AbelianVariety_2 K) :
    ((∃ x ∈ L, CompatiblePolynomialPresentation (x.2.2.relative_differential_annulus_bound β) A) → ∃ w ∈ explicit_constant_set Z κ q d L, CompatiblePolynomialPresentation (w.relative_differential_annulus_bound β) A) ∧
      ∀ w ∈ explicit_constant_set Z κ q d L, ∀ w' ∈ explicit_constant_set Z κ q d L, CompatiblePolynomialPresentation (w.relative_differential_annulus_bound β) A →
        CompatiblePolynomialPresentation (w'.relative_differential_annulus_bound β) A → w = w' := by
  classical
  simp only [explicit_constant_set, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | CompatiblePolynomialPresentation (x.2.2.relative_differential_annulus_bound β) A} (·.2.2.basis_coordinates_to_algebraic) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact ExplicitConstantsForm_1.basis_coordinates_injective ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem integral_basis_table_bound (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (basis_coordinates_to_algebraic β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : theta_pair_valuation_extension_bound (fun _ => b + n) D)
    (exists_integral_tuple_of_valuation_bound : uniform_polynomial_height_condition (fun _ => b + n) Q W) (hg : g ≤ b) (hν : rational_vector_bound T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (number_field_degree_bound_2 g q d).factorial = k)
    (hH : W ν k + 2 * extension_degree_bound g k ^ 2 = H) {out}
      (eq : flatten_form_family (explicit_form_families T δ g k q d H (int_matrix_family_bound T H)) = out) :
    (∀ w ∈ out, ∃ A : AbelianVariety_2 K, faltings_bound A = g ∧ ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧
      CompatiblePolynomialPresentation (w.relative_differential_annulus_bound β) A) ∧ ∀ A : AbelianVariety_2 K,
      (faltings_bound A = g → ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ w ∈ out, CompatiblePolynomialPresentation (w.relative_differential_annulus_bound β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, CompatiblePolynomialPresentation (w.relative_differential_annulus_bound β) A → CompatiblePolynomialPresentation (w'.relative_differential_annulus_bound β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := exists_graded_coefficient_model (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (matrix_family_bound_valid table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    integral_basis_place_estimate (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ place_action_on_set table)
    (fun p _ ι l => (basis_coordinate_norms_eq_one table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, rational_vector_bound]
    omega
  have scaled_ball_mean_le_integral := (abs_discr_le_of_embedding_bound_1 table).trans hν.le
  have above {A : AbelianVariety_2 K} (good : ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A) : abelian_variety_bound (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (basis_coordinate_norms_eq_one table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have exists_marked_curve_family (x) (hx : x ∈ encode_role_coordinates g k κ q T δ H (int_matrix_family_bound T H) ζ) :
    ∃ (c : _) (A : AbelianVariety_2 K), x.PolynomialBaseCompatibility φ β c ∧
      c.theta_value_entry_nonvanishing K ν ∧ c.InvariantPairApproximation (φ ζ) q (number_field_degree_bound_2 g q d) ∧ c.Isw_100 A ∧ faltings_bound A = g ∧
        ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A :=
    have ⟨c, is_unit_of_invertible_change, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, h_arg_8353, _⟩ := valid.base_change_degree_discriminant_bound
    ⟨c, A, is_unit_of_invertible_change, valid, deep, h_arg_8353, dim, dim.trans_le hg,
      (integral_basis_condition_iff int valid nine h_arg_8353).1 ⟨two, three⟩⟩
  have key := finset_condition_iff_compatible_presentation (β := β) (Z := eq_zero_of_infinite_zeros_fwd_diff f (int_matrix_family_bound T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, is_unit_of_invertible_change, valid, deep, a, -, good⟩ := exists_marked_curve_family x hx
    obtain ⟨c', B₀, fderiv_coordinate_change, valid', h_arg_2011, a', -⟩ := exists_marked_curve_family y hy
    have i := is_unit_of_invertible_change.2.2 A₀ a
    have i' := fderiv_coordinate_change.2.2 B₀ a'
    exact (real.paired_index_apply hκ is_unit_of_invertible_change fderiv_coordinate_change).trans ⟨fun l =>
      (i'.the_101 (number_field_theta_table_hypothesis_holds K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep h_arg_2011 a a' l)).the_101 (p.uniformization_kernel_comparison i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg scaled_ball_mean_le_integral (hg.trans le_self_add) (above good) valid valid' deep h_arg_2011 a a'
          ((p'.the_101 (i.uniformization_kernel_comparison p)).uniformization_kernel_comparison i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, is_unit_of_invertible_change, -, -, a, dim, good⟩ := exists_marked_curve_family x (mem_filter.1 hx).1
    exact ⟨A, dim, good, is_unit_of_invertible_change.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      exists_integral_tuple_of_valuation_bound K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg scaled_ball_mean_le_integral (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (integral_basis_condition_iff int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem integral_basis_estimate : eq_of_isomorphic_compatible_presentations := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : frame_index_condition (b + n) ν (field_complexity_bound (b + n) ν (recursive_integrality_bound e C (b + n))) :=
    matrix_condition_of_level_bound (polynomial_growth_of_scale h) (dimension_dvd_scale e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    integral_basis_table_bound table δ₀ int (matrix_bound_of_frame s).number_field_bound_of_matrix_bound (factorial_degree_integral_bound s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (nine_dvd_degree_bound_factorial _ _) rfl rfl rfl
      rfl
  simp only [bounded_integral_forms, bounded_explicit_forms, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.uniformization_kernel_comparison a).trdeg_quotient_of_ker_aeval.trans (i.trdeg_quotient_of_ker_aeval.trans (b.uniformization_kernel_comparison p').trdeg_quotient_of_ker_aeval)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.the_101 i)

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
