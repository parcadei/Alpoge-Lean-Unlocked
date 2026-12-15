import P.HomogeneousGradientEstimate_M24009
import P.FgAdjoinAndIsTranscendenceBasis_M51036
import P.EventuallyExistsAlgebraicModel_M24468
import P.InterField_MvPoly_M40003

set_option autoImplicit false
namespace UniformPoints_1.ValuedPolynomialExtensions_2
open MvPolynomial hiding funext
open IntermediateField Set UniformPoints_1.RecursiveDegreeBounds
open Filter hiding map
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem chain_conditions_transfer (h : ∀ t, NaturalScalarFamilyCondition n y t → NaturalScalarFamilyCondition n y' t) {P : MvPolynomial σ ℂ} (c : ChainMatrixConditions n y P) : ChainMatrixConditions n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem integral_lie_matrix_transport (h : ∀ t, NaturalScalarFamilyCondition n y t → NaturalScalarFamilyCondition n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : Int_100 n y η m f) : Int_100 n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, abv_100, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, chain_conditions_transfer h h4, chain_conditions_transfer h h5, chain_conditions_transfer h abv_100, h7⟩
theorem aeval_preserves_congruence (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : NaturalScalarFamilyCondition n (Sum.elim y₀ z) t → NaturalScalarFamilyCondition n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem eventually_bounded_family_relation_of_mem_adjoin (wd : SmoothHypersurfaces_1.EffectiveForm_1.dedekind_arithmetic_condition_11) (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → bounded_family_relation n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (UniformPoints_1.PolynomialDescent_1.valuation_eval_degree_bound h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ UniformPoints_1.PolynomialDescent_1.complex_of_rooted_direction_system T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (UniformPoints_1.PolynomialDescent_1.complex_of_rooted_direction_system T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem tendsto_of_flat_valuation_transfer (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (height_data_reindex : UniformPoints_1.valuation_conditions_comap_iff) (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map) (algebraic_bound_of_polynomial_bound : UniformPoints_1.intermediate_field_polynomial_condition_3) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (estimate_of_bounded_index : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : IrreducibleChartCriterion m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, ChainMatrixConditions n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, Int_100 n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.GeneralType_1 F (adjoin F (range x)) := by
  obtain ⟨tendsto_inv_pow_at_top_zero, m0, pair_eq_code_of_equality, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, h_loc_13048, hχ⟩ := exists_generators_and_derivations φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((exists_finite_coefficients_of_mem_adjoin F L φ _ y).2 _).2 e estimate_of_bounded_index A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (eval_jacobian_minor χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType_1 F W := algebraic_over_adjoined_coordinates exists_homogeneous_of_bounded_polynomial exi_138 h_loc_13048 (fun o => hypersurface_bound_of_jacobian χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 pair_eq_code_of_equality) ind m0 fun fg D exists_valuation_comparison_family o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((algebraic_bound_of_polynomial_bound F W χ _ y s r η m (f o) _ h_loc_13048 estimate_of_bounded_index (height_data_reindex F W fg _ _ D exists_valuation_comparison_family inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, h_loc_13048, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem uniform_points_of_effective_forms (wd : SmoothHypersurfaces_1.EffectiveForm_1.dedekind_arithmetic_condition_11) (tr : SmoothHypersurfaces_1.EffectiveForm_1.HeightTransfer_1) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (uniform_valued_extension_condition_holds : UniformBounds_1.intermediate_field_count_bound) (matrix_map_symm_map_1 : UniformBounds_1.PrimitiveElementPresentation) (grw : UniformPoints_1.eventual_polynomial_data_of_algebraicity) (height_data_reindex : UniformPoints_1.valuation_conditions_comap_iff) (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map)
    (algebraic_bound_of_polynomial_bound : UniformPoints_1.intermediate_field_polynomial_condition_3) : UniformPoints_1.exists_index_in_bounded_towers := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, estimate_of_bounded_index, h_mem_445⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, estimate_of_bounded_index⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, estimate_of_bounded_index⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← h_mem_445]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => tendsto_of_flat_valuation_transfer φ exists_homogeneous_of_bounded_polynomial exi_138 height_data_reindex exists_finite_coefficients_of_mem_adjoin algebraic_bound_of_polynomial_bound κ e estimate_of_bounded_index (homogeneous_gradient_estimate C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, chain_conditions_transfer (aeval_preserves_congruence grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, integral_lie_matrix_transport (aeval_preserves_congruence grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (uniform_valued_extension_condition_holds F L fg) gt fun W => matrix_map_symm_map_1 F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (eventually_bounded_family_relation_of_mem_adjoin φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (eventually_bounded_family_relation_of_mem_adjoin φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, NaturalScalarFamilyCondition n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (estimate_of_bounded_index.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (aeval_preserves_congruence grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, ChainMatrixConditions n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => eval_jacobian_minor φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((exists_finite_coefficients_of_mem_adjoin F L φ _ κ).2 _).2 e estimate_of_bounded_index P).mono fun n c => .inr ⟨_, chain_conditions_transfer (aeval_preserves_congruence grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, euler_derivation_extension⟩, h_le_7708, hn⟩, q, a0, image_mem_target⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := UniformPoints_1.PolynomialDescent_1.generic_point_degree_comparison T h_le_7708
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, euler_derivation_extension, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show NaturalScalarFamilyCondition n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (image_mem_target _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end UniformPoints_1.ValuedPolynomialExtensions_2
