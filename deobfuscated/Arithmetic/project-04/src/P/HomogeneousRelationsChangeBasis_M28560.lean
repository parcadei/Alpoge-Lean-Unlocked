import P.ArithmeticFunctionFamily_M32806

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds_1.ValuationCoordinates
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set MvPowerSeries
variable {k K σ σ' ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  {z : σ → K} {D : σ → Derivation k K K} {z' : σ' → K} {D' : σ' → Derivation k K K} {m : ℕ} {g : K}

theorem mem_theta_law_iff : g ∈ ThetaAdditionLaw D m ↔ ∀ O, DualDerivationBasis k O → EtaleSolution D O m g 1 := mem_valuation_submodule_iff
theorem eval_complexity_reindex_1 (D : σ → Derivation k K K) (e : σ' ≃ σ) (u : σ → K) : eval_complexity_bound (D ∘ e) (u ∘ e) = eval_complexity_bound D u :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))
theorem etale_solution_reindex_iff (D : σ → Derivation k K K) (e : σ' ≃ σ) {O : ValuationSubring K} {γ : O.ValueGroup} :
    EtaleSolution (D ∘ e) O m g γ ↔ EtaleSolution D O m g γ :=
  ⟨fun ⟨u, p, q⟩ => ⟨u ∘ e.symm, fun _ => p _, by
      have : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
      rwa [← eval_complexity_reindex_1 D e, this]⟩,
    fun ⟨u, p, q⟩ => ⟨u ∘ e, fun _ => p _, by rwa [eval_complexity_reindex_1]⟩⟩
theorem tripotent_decomposition_congr_1 (h : OrthogonalTripotentDecomposition z D) (e : σ' ≃ σ) : OrthogonalTripotentDecomposition (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun a b => (h.dual (e a) (e b)).trans (by simp)⟩
theorem nonempty_equiv_of_transcendence_bases {α β : Type} {x : α → K} {y : β → K} (a : IsTranscendenceBasis k x) (b : IsTranscendenceBasis k y) :
    Nonempty (α ≃ β) := Cardinal.eq.1 (a.cardinalMk_eq_trdeg.trans b.cardinalMk_eq_trdeg.symm)
theorem is_algebraic_of_le {S T : IntermediateField k K} (h : S ≤ T) (a : Algebra.IsAlgebraic S K) : Algebra.IsAlgebraic T K := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.tower_top (K := S) T
theorem paired_bounds_iff_theta_membership {x : ι → K} : PairedRepresentationBounds D m (fun O => (ht x O)⁻¹) g ↔ g ∈ ThetaAdditionLaw D m ∧ ∀ i, x i * g ∈ ThetaAdditionLaw D m := by
  simp only [mem_theta_law_iff]
  refine ⟨fun h => ⟨fun O o => (h O o).mono (inv_le_one_of_one_le₀ (one_le_height _ _)), fun i O o => (h O o).smul
    ((mul_inv_le_iff₀ (dot_one_pos_of_nonneg _ _)).2 (by rw [one_mul]; exact log_height_le_of_comparison x O i))⟩, fun h O o => ?_⟩
  obtain ⟨β, hβ, exi_122, e⟩ := exists_valuation_eq_height x O
  have a : EtaleSolution D O m (β * g) 1 := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [one_mul]; exact h.1 O o
    · exact h.2 i O o
  have := a.smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, e, mul_one])
  rwa [inv_mul_cancel_left₀ exi_122] at this
theorem mem_filtered_section_of_step {F : Type} [Field F] [Algebra k F] [Algebra F K] (τ : F →ₐ[k] MvPowerSeries σ F) {U : Set K} (u : ι → K)
    (c : ι → F) (h : range u ⊆ U) : valuation_bound_of_derivation_stability τ u c ∈ FilteredRationalSection τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem boolean_product_sum_eq_monomial (τ : K →ₐ[k] MvPowerSeries σ K) (y : σ → K) (h : ∀ i, τ (y i) = C (y i) + X i) (g : K) :
    valuation_bound_of_derivation_stability τ (fun p : σ → Bool => ∏ i, cond (p i) g (-(y i * g))) (fun p => ∏ i, cond (p i) (y i) 1) =
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g) := by
  have e : ∀ i, ∑ t : Bool, C (cond t g (-(y i * g))) * MvPowerSeries.map (algebraMap K K) (τ (cond t (y i) 1)) =
      monomial (Finsupp.single i 1) g := fun i => by
    have : (monomial (Finsupp.single i 1) g : MvPowerSeries σ K) = C g * X i := by
      rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    rw [this, Fintype.sum_bool, Bool.cond_true, Bool.cond_true, Bool.cond_false, Bool.cond_false, h, _root_.map_one, _root_.map_one,
      _root_.map_add, map_C, map_X, _root_.map_neg, _root_.map_mul]
    change C g * (C (y i) + X i) + _ = _
    ring
  rw [← prod_monomial, ← Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [valuation_bound_of_derivation_stability, _root_.map_prod, Finset.prod_mul_distrib]
variable [CharZero k]
theorem homogeneous_relations_change_basis (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (h : OrthogonalTripotentDecomposition z D) (h' : OrthogonalTripotentDecomposition z' D') :
    ∃ c ≠ 0, ∀ (O : ValuationSubring K) m g γ, EtaleSolution D O m g γ ↔ EtaleSolution D' O m (c ^ m * g) γ := by
  obtain ⟨e⟩ := nonempty_equiv_of_transcendence_bases h.tb h'.tb
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ u, eval_complexity_bound (D' ∘ e) u = c * eval_complexity_bound D u :=
    have := (exists_homogeneous_of_bounded_polynomial k K h.fg σ z h.tb).2 _ _ (tripotent_decomposition_congr_1 h' e)
    ⟨_, this.1, this.2 D h⟩
  refine ⟨c, c0, fun O m g γ => ?_⟩
  rw [← etale_solution_reindex_iff D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc u, _root_.map_mul, _root_.map_mul, _root_.map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
theorem exists_transcendence_basis_with_denominator (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (f : OrthogonalTripotentDecomposition z D) : Ari_100 k K m ↔
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ ThetaAdditionLaw D m ∧ ∀ i, y i * g ∈ ThetaAdditionLaw D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, symmetric_shear_conjugation, h⟩
    obtain ⟨c, c0, hc⟩ := homogeneous_relations_change_basis exists_homogeneous_of_bounded_polynomial f' f
    obtain ⟨e⟩ := nonempty_equiv_of_transcendence_bases f.tb f'.tb
    have := paired_bounds_iff_theta_membership.1 (show PairedRepresentationBounds D m (fun O => (ht z' O)⁻¹) (c ^ m * g) from fun O o => (hc O m g _).1 (h O o))
    exact ⟨z' ∘ e, f'.tb.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) symmetric_shear_conjugation, this.1, fun i => this.2 _⟩
  · rintro ⟨y, tb, g, symmetric_shear_conjugation, h⟩
    obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k K f.fg σ y tb).1
    obtain ⟨c, c0, hc⟩ := homogeneous_relations_change_basis exists_homogeneous_of_bounded_polynomial f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) symmetric_shear_conjugation, fun O o => (hc O m g _).1 (paired_bounds_iff_theta_membership.2 h O o)⟩

theorem uniform_algebra_bounds_of_dehomogenization (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (fin : UniformBounds_1.complex_family_condition) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) : UniformBounds_1.ideal_extension_condition := by
  intro k K _ _ _ _ fg σ _ _ z D f m
  refine ⟨?_, fun m' => mul_le.2 fun a ha b hb => mem_theta_law_iff.2 fun O o => ?_, fun σ' _ _ z' D' f' => ?_, ⟨fun h => ?_, fun ⟨h, al⟩ => ?_⟩,
    fun h => ⟨fun j eventually_eq_of_equal_invariants => ?_, ?_⟩, fun gt => ?_⟩
  · obtain ⟨δ, d0, c, n, μ, h⟩ := fin k K fg σ z D f σ z
    have w : (span k {(δ ^ (m + 0 + 1))⁻¹} * (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * map_aeval_eq_zero_of_ker_le k μ)).FG :=
      (fg_span_singleton _).mul (((fg_span ((finite_range z).insert 1)).pow _).mul (coordinate_chart_fg μ))
    have := (fg_iff_finiteDimensional _).1 w
    refine (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le (S₂ := span k {(δ ^ (m + 0 + 1))⁻¹} *
      (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * map_aeval_eq_zero_of_ker_le k μ)) fun g hg => ?_)
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := k) (δ ^ (m + 0 + 1))⁻¹)
      (h m 0 g fun O o => (mem_theta_law_iff.1 hg O o).mono (pow_zero _).ge)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ d0)] at this
  · exact ((mem_theta_law_iff.1 ha O o).mul (mem_theta_law_iff.1 hb O o)).mono (mul_one _).le
  · obtain ⟨c, c0, hc⟩ := homogeneous_relations_change_basis exists_homogeneous_of_bounded_polynomial f f'
    exact ⟨c, c0, fun m g => by simp only [mem_theta_law_iff, hc]⟩
  · obtain ⟨y, tb, g, symmetric_shear_conjugation, h1, h2⟩ := (exists_transcendence_basis_with_denominator exists_homogeneous_of_bounded_polynomial f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, symmetric_shear_conjugation⟩, is_algebraic_of_le (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ symmetric_shear_conjugation).symm⟩
  · obtain ⟨g, h1, symmetric_shear_conjugation⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ ThetaAdditionLaw D m, a / g ∈ adjoin k {a | a * g ∈ ThetaAdditionLaw D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ ThetaAdditionLaw D m by rwa [div_mul_cancel₀ _ symmetric_shear_conjugation])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ ThetaAdditionLaw D m}) K := is_algebraic_of_le (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ symmetric_shear_conjugation]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ ThetaAdditionLaw D m}
    obtain ⟨e⟩ := nonempty_equiv_of_transcendence_bases f.tb t2
    exact (exists_transcendence_basis_with_denominator exists_homogeneous_of_bounded_polynomial f).2 ⟨_, t2.comp_equiv e, g, symmetric_shear_conjugation, h1, fun i => t1 (e i).2⟩
  · obtain ⟨σ', _, _, z', D', f', g, symmetric_shear_conjugation, h⟩ := h
    exact ⟨σ', _, _, z', D', f', g ^ j, pow_ne_zero _ symmetric_shear_conjugation, fun O o => ((h O o).pow j).mono
      (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (one_le_height _ _)) eventually_eq_of_equal_invariants.ne')⟩
  · obtain ⟨y, tb, g, symmetric_shear_conjugation, h1, h2⟩ := (exists_transcendence_basis_with_denominator exists_homogeneous_of_bounded_polynomial f).1 h
    obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k K f.fg σ y tb).1
    obtain ⟨⟨τ, T⟩, hτ⟩ := exists_unique_power_series_lift.1 k K fg σ y D' f'
    refine ⟨σ, inferInstance, inferInstance, y, D', τ, fun _ => 1, ∑ i, Finsupp.single i 1, T, fun i => ⟨one_pos, ?_⟩,
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g), ?_, ?_, fun γ' n1 power_growth_estimate_of_le_pow => (power_growth_estimate_of_le_pow (coeff_monomial_ne n1 _)).elim⟩
    · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    · rw [← boolean_product_sum_eq_monomial τ y (hτ τ T) g]
      refine mem_filtered_section_of_step τ _ _ ?_
      rintro _ ⟨p, rfl⟩
      refine mem_theta_law_iff.2 fun O o => ?_
      have := etale_solution_finset_prod (D := D) (O := O) Finset.univ (m := fun _ : σ => m) (g := fun i => cond (p i) g (-(y i * g)))
        (γ := fun _ => 1) fun i _ => by
          cases p i
          · exact mem_theta_law_iff.1 (neg_mem (h2 i)) O o
          · exact mem_theta_law_iff.1 h1 O o
      rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.prod_const_one] at this
    · rw [coeff_monomial_same]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => symmetric_shear_conjugation
  · obtain ⟨S, hS⟩ := f.fg
    obtain ⟨m, m0, g, symmetric_shear_conjugation, h⟩ := (exi_138 k K fg σ z D f S Subtype.val).1 gt
    obtain ⟨h1, h2⟩ := paired_bounds_iff_theta_membership.1 h
    refine ⟨m, m0, (Submodule.ne_bot_iff _).2 ⟨g, h1, symmetric_shear_conjugation⟩, top_le_iff.1 (hS.ge.trans (adjoin.mono k _ _ fun a ha => ?_))⟩
    exact ⟨_, h2 ⟨a, ha⟩, g, h1, (mul_div_cancel_right₀ _ symmetric_shear_conjugation).symm⟩

end UniformBounds_1.ValuationCoordinates
