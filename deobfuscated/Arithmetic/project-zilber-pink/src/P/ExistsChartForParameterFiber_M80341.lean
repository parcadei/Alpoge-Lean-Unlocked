import P.CommonFormallyEtaleHypersurfaceChart_M43593
import P.FiniteCriterionOfSpecialization_M59918

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top.IntegralPolynomialMatrices
open MvPolynomial Module Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.descends_to_subfield
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Alg_100)

theorem ev_algebra_map_mul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def finite_place_sum {κ : Type} (k : BoundedLieFiltration) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {h_arg_14064 : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def exists_combined_theta_data (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def PeriodGrowthBounds (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem PeriodGrowthBounds.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : PeriodGrowthBounds φ W x) (s : ℂ) : PeriodGrowthBounds φ W (s • x) := fun k P a b => by
  rw [ev_algebra_map_mul a, h k P a b, mul_zero]
theorem combine_theta_smul (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : exists_combined_theta_data (s • p) (s' • q) = (s * s') • exists_combined_theta_data p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem exists_chart_for_parameter_fiber (fib : analytic_continuation_hypothesis_1) [Fintype κ] [Fintype κ'] (m : SiegelGeometry.F.ProjectiveImageCriterion X₁ θ 𝒯) (m' : SiegelGeometry.F.ProjectiveImageCriterion X₂ θ' h_arg_14064)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (transfer_definable_iff_from_distinguished_model : SiegelGeometry.F.ideal_locus_condition (fun τ => exists_combined_theta_data (θ (π τ)) (θ' (π' τ))) Alg_100 W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | PeriodGrowthBounds (fun τ => exists_combined_theta_data (θ (π τ)) (θ' (π' τ))) W (exists_combined_theta_data (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : h_arg_14064) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : BoundedLieFiltration) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → finite_place_sum k η (θ (π τ)) →
      ∃ k' : BoundedLieFiltration, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ finite_place_sum k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => exists_combined_theta_data (θ (π τ)) (θ' (π' τ))) = φ at transfer_definable_iff_from_distinguished_model cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ PeriodGrowthBounds φ W (exists_combined_theta_data p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ Alg_100), eval x (map (algebraMap Alg_100 ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') Alg_100, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (exists_combined_theta_data p (q ∘ some))).toLinearMap)).2 ?_ (transfer_definable_iff_from_distinguished_model k P a b)
      rintro Q ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, definable_formula_exists_arrays μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') Alg_100)) Q) =
            eval (exists_combined_theta_data p (q ∘ some)) (map (algebraMap Alg_100 ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [exists_combined_theta_data])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ bracket_quadratic_form_le eva_104))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, HomogeneousEliminationData (θ x) p) ∧ ∃ x' ∈ X₂, HomogeneousEliminationData (θ' x') (q ∘ some) := fun p q ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (mixed_anticommutator_eq_scaled_delta.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (exists_combined_theta_data p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← ev_algebra_map_mul a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := h_le_4472 k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, mixed_anticommutator_eq_scaled_delta, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (exists_combined_theta_data p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← ev_algebra_map_mul a]
        rfl
      have := h_le_4472 k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap Alg_100 ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (ratio_eq_of_homogeneous_elimination_1 b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, combine_theta_smul, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 le_one_sub_inv_mul coordinate_bound_of_growth h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 le_one_sub_inv_mul i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, combine_theta_smul]
    exact PeriodGrowthBounds.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) coordinate_bound_of_growth
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', evr_100, blm_100, def_100, s' / θ' (π' τ) c₁, div_ne_zero par_102 a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact auxiliary_height_bound (some (some j))

theorem exists_quartic_duplication_matrix (fib : analytic_continuation_hypothesis_1) [Fintype κ] [Fintype κ'] (m : SiegelGeometry.F.ProjectiveImageCriterion X₁ θ 𝒯) (m' : SiegelGeometry.F.ProjectiveImageCriterion X₂ θ' h_arg_14064)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (transfer_definable_iff_from_distinguished_model : SiegelGeometry.F.ideal_locus_condition (fun τ => exists_combined_theta_data (θ (π τ)) (θ' (π' τ))) Alg_100 W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | PeriodGrowthBounds (fun τ => exists_combined_theta_data (θ (π τ)) (θ' (π' τ))) W (exists_combined_theta_data (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : BoundedLieFiltration) η, FiniteDimensional ℚ k → 0 ≤ η → finite_place_sum k η (θ (π τ)) →
      ∃ k' : BoundedLieFiltration, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ finite_place_sum k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × h_arg_14064 => exists_chart_for_parameter_fiber fib m m' hW transfer_definable_iff_from_distinguished_model cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η coordinate_bound_of_growth h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.exists_bounded_eliminant_of_invariant_family _ (hW τ h).1
  obtain ⟨T', t', le_one_sub_inv_mul⟩ := m'.exists_bounded_eliminant_of_invariant_family _ (hW τ h).2
  obtain ⟨k', evr_100, blm_100, def_100, s, s0, par_102⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 le_one_sub_inv_mul coordinate_bound_of_growth h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', evr_100, blm_100, def_100.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(par_102 i).1, (par_102 i).2.1, fun σ =>
    ((par_102 i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : IsHypersurfacePresentation} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem mem_associated_space {y : complex_coordinate_condition D.n ℝ} {a : complex_coordinate_condition D.n ℚ} (e : centralizes_rational_vector D y a) : a ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := mem_matrix_centralizer_iff.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [exists_section_derivative_matrix, b, c, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ derivation_residue_set (LinearMap.ker (ad D.L ℚ a).mulVecLin) := mem_real_span_of_rational_duals.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, show ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.subobject_of_weighted_submodule y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [ad_mul_vec_eq_neg_swap, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem gluing_exception_measure (x a : complex_coordinate_condition D.n ℝ) (x' a' : complex_coordinate_condition D'.n ℝ) : thi_100 e x x' - thi_100 e a a' = thi_100 e (x - a) (x' - a') := funext fun i => by
  simp only [thi_100, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem frame_matrix_inl (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : (fun i => thi_100 e x x' (e (.inl i))) = x := funext fun i => by simp [thi_100]
theorem frame_right_apply (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : (fun i => thi_100 e x x' (e (.inr i))) = x' := funext fun i => by simp [thi_100]
theorem frame_coordinates_reconstruct_vector (w : complex_coordinate_condition E.n ℝ) : thi_100 e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [thi_100]
theorem frame_action_compatibility {γ : matrix_transformation_group E.n} {a : matrix_transformation_group D.n} {b : matrix_transformation_group D'.n} (h : γ.1 = block_diagonal_adjoint e a.1 b.1) (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) :
    arithmeticAction_1 γ (thi_100 e x x') = thi_100 e (arithmeticAction_1 a x) (arithmeticAction_1 b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [arithmeticAction_1, h, block_diagonal_adjoint, thi_100, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : complex_coordinate_condition D'.n ℝ}
theorem translated_lie_morphism_condition (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (exists_common_valuation_denominator : ad D'.L ℝ z * exists_positive_trace_ratio α = 0 ∧ D'.aev_100 (D'.subobject_of_weighted_submodule z) = ⊥)
    {y₁ : complex_coordinate_condition D.n ℝ} (cm : D.complex_matrix_function_condition y₁) (mem : exists_positive_trace_ratio α *ᵥ y₁ + z ∈ D'.X) {U : RootCorootAxioms D.n} (inu_100 : D.ultrafilter_bounded U y₁) :
    D'.complex_matrix_function_condition (exists_positive_trace_ratio α *ᵥ y₁ + z) ∧ CanonicalAnticommutationRelations D D' U α y₁ (exists_positive_trace_ratio α *ᵥ y₁ + z) := by
  have exists_integral_commutator_expansion : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, centralizes_rational_vector D' z (α *ᵥ x) := fun x => by rw [centralizes_rational_vector, ← lifted_matrix_mul_vec, mulVec_mulVec, exists_common_valuation_denominator.1, zero_mulVec]
  have norm_bound_operator_action : ∀ a ∈ (D.subobject_of_weighted_submodule y₁).map α.mulVecLin ⊔ D'.subobject_of_weighted_submodule z, ∀ b ∈ (D.subobject_of_weighted_submodule y₁).map α.mulVecLin ⊔ D'.subobject_of_weighted_submodule z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, evr_100, rfl⟩, b', blm_100, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, ad_add_3, add_mulVec, mulVec_add, mulVec_add, ← exists_integral_commutator_expansion, mem_matrix_centralizer_iff.1 (mem_centralizer_iff_forall_mul_comm.1 cm.2 evr_100) a a1,
      ad_mul_vec_eq_neg_swap _ b', mem_matrix_centralizer_iff.1 (mem_associated_space (hz a)) b' blm_100, mem_matrix_centralizer_iff.1 (mem_associated_space (hz b)) a' a2, mem_matrix_centralizer_iff.1 (mem_centralizer_iff_forall_mul_comm.1 exists_common_valuation_denominator.2 blm_100) a' a2]
    simp
  have l : D'.subobject_of_weighted_submodule (exists_positive_trace_ratio α *ᵥ y₁ + z) ≤ (D.subobject_of_weighted_submodule y₁).map α.mulVecLin ⊔ D'.subobject_of_weighted_submodule z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [norm_bound_operator_action a ha b hb]
      exact zero_mem _
    · rw [derivation_residue_sup, map_mem_of_generators_mem]
      exact Submodule.add_mem_sup ⟨y₁, (small_range_sequence_of_det cm.1).2.2, rfl⟩ (mem_residue_set_sinf.2 fun _ => And.right)
  refine ⟨⟨mem, mem_centralizer_iff_forall_mul_comm.2 fun b hb => mem_matrix_centralizer_iff.2 fun a ha => norm_bound_operator_action a (l ha) b (l hb)⟩, inu_100, mem, fun x _ => ⟨fun x' _ => exists_integral_commutator_expansion x x', ?_⟩⟩
  rw [ad_add_3, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, ad_mul_vec_eq_neg_swap, ad_rat_cast_2, mulVec_mulVec, ← matrix_transform_mul_1, ← lie,
    matrix_transform_mul_1, ← mulVec_mulVec, ← ad_rat_cast_2, ad_mul_vec_eq_neg_swap (cartier_operator_of_perfect_field x), mulVec_neg, neg_neg]

theorem exists_nearby_value_with_bounded_finset (lp : analytic_polynomial_condition_17) (valuation_bound_polynomial_eval : analytic_polynomial_principle e) {U : RootCorootAxioms D.n} {G : RootCorootAxioms E.n} (h_loc_9297 : ∀ x x', thi_100 e x x' ∈ derivation_residue_set G ↔ x ∈ derivation_residue_set U ∧ x' = exists_positive_trace_ratio α *ᵥ x)
    (y₁ x : complex_coordinate_condition D.n ℝ) : {x' | thi_100 e x x' ∈ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul 3) (E.analytic_sequence_of_auxiliary_hypotheses G (thi_100 e y₁ (exists_positive_trace_ratio α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (matrix_transformation_group n) := fun n =>
    have : Countable (transform_compatible n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : matrix_transformation_group D.n × matrix_transformation_group D'.n => arithmeticAction_1 g.2 (exists_positive_trace_ratio α *ᵥ arithmeticAction_1 g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e valuation_bound_polynomial_eval).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, thi_100 e a b = w := ⟨_, _, frame_coordinates_reconstruct_vector e w⟩
  rw [gluing_exception_measure, h_loc_9297, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [frame_action_compatibility e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [frame_matrix_inl, frame_right_apply] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]

theorem theta_data_sum_decomposition {κ κ' : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ) :
    exists_generators_with_coordinate_ratios e θ θ' = fun w => exists_combined_theta_data (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end finite_scale_index.Top.IntegralPolynomialMatrices
