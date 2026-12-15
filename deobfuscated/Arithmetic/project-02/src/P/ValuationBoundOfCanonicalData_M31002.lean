import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace small_range_analytic_section_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem witt_lift_of_coordinate_congruence {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem atlas_invariant_under_adjoint {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) : M.Pol_101 (S.adj_100 β) = M.Pol_101 β := by
  ext a
  simp only [AnalyticLocalSection.Pol_101, AnalyticLocalSection.Over, S.pointwise_refl_eq_1]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem mem_moved_set_iff_1 {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} : β ∈ S.filtration_data_of_injective_cast ↔ S.adj_100 β ≠ β := by
  simp [FiniteFieldFamily.filtration_data_of_injective_cast]

theorem adjoint_mem_iff {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} : S.adj_100 β ∈ S.filtration_data_of_injective_cast ↔ β ∈ S.filtration_data_of_injective_cast := by
  rw [mem_moved_set_iff_1, mem_moved_set_iff_1, S.pointwise_refl_eq_1, ne_comm]

theorem constant_mem_and_eval {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, valuation_aeval_le_pow V h0, one_div, ← map_inv₀]
  exact hV _

theorem exists_power_series_solution_1 [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) {t : Ω} (hB : TrivialPolynomialReduction L t) {X : Frame Ω F} {b : AbsoluteValueExtensionPoint L t}
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (pre : LocalSectionSlopeCondition b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.Pol_101 β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : Place_1 Ω F, y.R = V ∧ M.sp y = β) := by
  rcases valuation_ring_top_or_place (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.has_100.algebraic_field_condition_1 Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((transcendence_basis_specialization_step.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem compatible_local_factor_comparison [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) {t : Ω} (hB : TrivialPolynomialReduction L t) {X : Frame Ω F} {b : AbsoluteValueExtensionPoint L t}
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (pre : LocalSectionSlopeCondition b.1 M) {n : ℕ} {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G)
    (exists_linear_derivation_matrix : height_ratio_le M G = n • X.K) {V : ValuationSubring F} {β : S.monodromy_comparison_condition}
    (hc : V = ⊤ ∨ ∃ y : Place_1 Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, h_loc_6184, -⟩ := (transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have eva_108 : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((valuation_aeval_le_pow _ eva_108).2 (ValuationSubring.mem_top _)) ((valuation_aeval_le_pow _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have ten_101 := ((transcendence_basis_specialization_step.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (transcendence_basis_specialization_step.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (transcendence_basis_specialization_step.one L Ω F t hB X b S M pre _ ten_101.1).1 y (M.sp y) (.inl rfl)
    rw [exists_linear_derivation_matrix] at h1
    rw [ten_101.2.1, h_loc_6184] at h2
    have e : y.valuation_pow_degree_le_of_total_degree_le (G (M.sp y)) = y.valuation_pow_degree_le_of_total_degree_le ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((valuation_le_iff_order_bound k.has_100 y eva_108).2 (.inr e.ge)) ((valuation_le_iff_order_bound k.has_100 y (hG.ne _)).2 (.inr e.le))

theorem monodromy_comparison_of_atlas {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {P : Finset S.monodromy_comparison_condition}
    (hP : IntegralModelGeneration X b M P) {V : ValuationSubring F} {β : S.monodromy_comparison_condition} (hO : ∀ a ∈ M.Pol_101 β, a ∈ V) (β' : S.monodromy_comparison_condition)
    (hβ' : β' = β ∨ β' = S.adj_100 β) : indexed_univariate_polynomial M P β' ∈ V := by
  unfold indexed_univariate_polynomial
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← atlas_invariant_under_adjoint]; exact (hP.model.par _).1
  · exact V.one_mem

theorem valuation_atlas_compatibility {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {P : Finset S.monodromy_comparison_condition}
    (hP : IntegralModelGeneration X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.monodromy_comparison_condition}
    (hO : ∀ a ∈ M.Pol_101 β, a ∈ V) : V.valuation (indexed_univariate_polynomial M P β) = 1 := by
  unfold indexed_univariate_polynomial
  split_ifs with h
  · have hn : β ∈ S.filtration_data_of_injective_cast := by
      rcases h with h | h
      · exact hP.sub h
      · exact adjoint_mem_iff.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.adj_100 β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← atlas_invariant_under_adjoint]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.adj_100 β)) := by rw [e, constant_mem_and_eval hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem generator_valuation_of_monodromy [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) {t : Ω} (hB : TrivialPolynomialReduction L t) {X : Frame Ω F} {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (pre : LocalSectionSlopeCondition b.1 M) (V : ValuationSubring F) (β : S.monodromy_comparison_condition) :
    V.valuation (M.gen X (S.adj_100 β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.filtration_data_of_injective_cast
  · rw [(k.model.finite_valuation_condition_8 L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [mem_moved_set_iff_1, not_not] at hn
    rw [hn]

theorem curve_discriminant_estimate [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) {t : Ω} (hB : TrivialPolynomialReduction L t) {E : Ext Ω F ρ r} {b : AbsoluteValueExtensionPoint L t}
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {P : Finset S.monodromy_comparison_condition} (hP : IntegralModelGeneration E.X b.1 M P) {io : S.monodromy_comparison_condition → Fin ρ}
    {f : Fin ρ → F} {lam : S.monodromy_comparison_condition → Fin ρ → F} (hF : Fra_100 E M P io f lam) {V : ValuationSubring F} {β : S.monodromy_comparison_condition}
    (hc : V = ⊤ ∨ ∃ y : Place_1 Ω F, y.R = V ∧ M.sp y = β) (β' : S.monodromy_comparison_condition) (hβ' : β' = β ∨ β' = S.adj_100 β)
    (j : Fin ρ) : indexed_univariate_polynomial M P β' / M.gen E.X β' * (lam β' j - E.transfer_derivation_bounds V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.pointwise_refl_eq_1 _).symm
    have h1 : (E.transfer_derivation_bounds y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.has_100.field_algebra_condition_4 Ω F y _).2 (hF.reg β' y hO j)
    have h2 : indexed_univariate_polynomial M P β' ∈ y.R := by
      unfold indexed_univariate_polynomial
      split_ifs
      · exact (((transcendence_basis_specialization_step.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : indexed_univariate_polynomial M P β' / M.gen E.X β' * (lam β' j - E.transfer_derivation_bounds y.R j) =
        indexed_univariate_polynomial M P β' * -((E.transfer_derivation_bounds y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem valuation_bound_of_canonical_data [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) (h_loc_23090 : has_valuation_lift) {t : Ω} (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    {E : Ext Ω F ρ r} (hcan : frame_valuation_condition_1 L t E.X E.l E.k) {b : AbsoluteValueExtensionPoint L t} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    {P : Finset S.monodromy_comparison_condition} (hP : IntegralModelGeneration E.X b.1 M P) {io : S.monodromy_comparison_condition → Fin ρ} {f : Fin ρ → F} {lam : S.monodromy_comparison_condition → Fin ρ → F}
    {n : ℕ} {G : S.monodromy_comparison_condition → F} {τ : Ω} {d : Finset (ValuedLinearData Ω F ρ)} (hF : Fra_100 E M P io f lam)
    (hG : ContainsSpecialLinear_1 E.X M n G) (h_ne_zero_1238 : NormalizedValuedFrame E.X M P τ lam G d) : SmallRangeSequence E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by rw [h_ne_zero_1238.exists_uniformization_lattice.2]; exact Set.mem_insert _ _
      simpa [eval_sum_smul_basis] using this
    exact ⟨i, hi, by rw [h_ne_zero_1238.exists_uniformization_lattice.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, h_ne_zero_1238.exists_uniformization_lattice.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := exists_power_series_solution_1 (X := E.X) k transcendence_basis_specialization_step hB pre V hV
  have finite_family_of_valuation_bound : exists_injective_matrix_extension d V = V.valuation (G β) := h_ne_zero_1238.size β V hO
  have h_le_1258 := h_loc_23090 L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_le_1258
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left h_le_1258
  have h_loc_10308 : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact compatible_local_factor_comparison k transcendence_basis_specialization_step hB pre hG.exists_finite_bihomogeneous_relations hG.exists_linear_derivation_matrix hc
  have hlo_136 := h_ne_zero_1238.span β V hO
  have h_loc_3002 : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {exists_uniform_exponent_for_matrix_coefficients E.X M P lam β, exists_uniform_exponent_for_matrix_coefficients E.X M P lam (S.adj_100 β)})) := fun i hi => by
    rw [← hlo_136]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := valuation_atlas_compatibility hP hV hO
  have hxo : V.valuation (indexed_univariate_polynomial M P (S.adj_100 β)) ≤ 1 := (V.valuation_le_one_iff _).2 (monodromy_comparison_of_atlas hP hO _ (.inr rfl))
  have h_loc_20591 := generator_valuation_of_monodromy (X := E.X) k hB pre V β
  have hsg : exists_combined_theta_data d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine witt_lift_of_coordinate_congruence (LinearMap.snd F _ F) _ ?_ (h_loc_3002 i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [exists_uniform_exponent_for_matrix_coefficients, hx1]
        · simp only [exists_uniform_exponent_for_matrix_coefficients, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [h_loc_20591, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
        rw [hlo_136]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := witt_lift_of_coordinate_congruence (LinearMap.snd F _ F) (exists_combined_theta_data d V) ?_ hu
      · simpa [exists_uniform_exponent_for_matrix_coefficients, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [finite_family_of_valuation_bound, h_loc_10308, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, h_loc_10308, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [finite_family_of_valuation_bound]
    let φ : GermExpressionBound F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.transfer_derivation_bounds V j • LinearMap.snd F _ F
    have hφ : ∀ g : GermExpressionBound F ρ, φ g = g.1 j - g.2 * E.transfer_derivation_bounds V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine witt_lift_of_coordinate_congruence φ _ ?_ (h_loc_3002 i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.adj_100 β) → V.valuation ((G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β').1 j -
          (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β').2 * E.transfer_derivation_bounds V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β').1 j - (G β • exists_uniform_exponent_for_matrix_coefficients E.X M P lam β').2 * E.transfer_derivation_bounds V j =
            G β * (indexed_univariate_polynomial M P β' / M.gen E.X β' * (lam β' j - E.transfer_derivation_bounds V j)) := by
          simp only [exists_uniform_exponent_for_matrix_coefficients, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (curve_discriminant_estimate k transcendence_basis_specialization_step hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end small_range_analytic_section_condition

theorem relative_valuation_criterion : intermediate_valuation_generation := by
  intro k transcendence_basis_specialization_step h_loc_23090 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL h_ne_zero_1238
  exact small_range_analytic_section_condition.valuation_bound_of_canonical_data k transcendence_basis_specialization_step h_loc_23090 hB hg hE.can hP hF hG h_ne_zero_1238

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
