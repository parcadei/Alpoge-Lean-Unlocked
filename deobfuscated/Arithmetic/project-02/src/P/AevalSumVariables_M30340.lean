module
public import P.ExistsGenericEvaluation_M08659
public import P.AevalSumElimConstants_M04011
public import P.ExistsPolynomialForSeparableFibers_M49372
public import P.AlgebraicSizeUnderEmbedding_M17270
public import P.PrimePowerWindowBounds_M12406
public import P.EffectiveFormBoundMono_M82951
public import P.AevalSmulOfIsHomogeneous_M50838
public import P.FgAdjoinAndIsTranscendenceBasis_M85583
public import P.HomogeneousEvalOfCompatiblePoints_M68119
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

theorem aeval_sum_variables {S : SmoothHomogeneousPresentation} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (cartier_operator_of_perfect_field : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (cartier_operator_of_perfect_field i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (cartier_operator_of_perfect_field i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem exceptional_point_base_change {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {S : SmoothHomogeneousPresentation} {g M : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) (h_le_8841 : g ≤ M) {q : S.G.FieldValuedPoint S.E} {definable_of_reindexed_polynomials : Fin (S.r + 1) → S.E} (hq : q.BaseChangeCompatibility definable_of_reindexed_polynomials)
    (hxq : ∀ l, Exceptional_1 M fun _ : Unit => definable_of_reindexed_polynomials l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) (l : Fin (S.r + 1)) : Exceptional_1 (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, h_loc_15469, h_loc_16723⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q definable_of_reindexed_polynomials definable_of_reindexed_polynomials hq hq
  have hz : (q - q).BaseChangeCompatibility fun l => aeval (Sum.elim definable_of_reindexed_polynomials definable_of_reindexed_polynomials) (S.G.law j l) := S.G.sound S.E q q definable_of_reindexed_polynomials definable_of_reindexed_polynomials hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, h_loc_5603⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h0 hz
  choose qq hqb h_loc_5649 using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) definable_of_reindexed_polynomials with h_loc_14994
  have com_102 : ∀ l, aeval (Sum.elim definable_of_reindexed_polynomials definable_of_reindexed_polynomials) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [specialize_option_relation S (h_loc_5649 j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, Exceptional_1 M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, h_loc_15469.mono h_le_8841, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [h_loc_16723, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, Bounded_1 M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((bombieri_lang_height_conjecture_holds_1 _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono h_le_8841
  have hlo : aeval (Sum.elim definable_of_reindexed_polynomials definable_of_reindexed_polynomials) (S.G.law j o) = u := by
    have := congrFun h_loc_5603 o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have h_le_2620 : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← com_102, ← com_102, hlo]
    have := congrFun h_loc_5603 l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← com_102, hlo]; exact hu
  rw [h_le_2620]
  exact exceptional_polynomial_ratio hG hT W hW (hB l) (hB o) hB0

theorem field_condition_of_scalar_extension {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_loc_7162 : prime_ideal_bound_1 G) (h_mem_603 : normalized_homogeneous_specialization G)
    (torsion_points : galois_valuation_condition_1 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hA : S.number_field_parameter_condition g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.FieldValuedPoint L} {h_arg_5312 : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.field_point_coordinate_condition_1 g δ h_arg_5312 b T)
    {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (hH : S.binary_witt_polynomials δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.projective_chart_condition_1 o e) (h0 : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.FieldValuedPoint Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.BaseChangeCompatibility ζ ∧ ζ o = 1 ∧ S.binary_witt_polynomials Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      bounded_exceptional_finset (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.BaseChangeCompatibility (fun l => aeval ζ (f l)) ∧
      S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.homogeneous_chart_data g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, h_loc_18639, ζ, T₀, int_109, h_loc_8499, hgen⟩ := exists_generic_evaluation S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set h_loc_24140 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with h_loc_12754
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have h_loc_16558 : h_loc_24140.BaseChangeCompatibility ξ := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) int_109.2.1
  have h_loc_14030 : S.binary_witt_polynomials h_loc_24140 = Set.univ := by
    have h := S.witt_polynomials_map_invariant (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [h_loc_8499] at h
    exact h
  obtain ⟨n, Ψ, o', y, form_nonneg_of_mem, h_ne_zero_496, nonvanishing_on_closed_ball_of_frequently, hinv, hy, h_arg_1823, uniform_points_of_torsion_orbit_sum⟩ := exists_polynomial_for_separable_fibers hG hT h_mem_603 S hS int_109 h_loc_8499 hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have h_le_3330 : g ≤ m₁ := hG.le_iterate_of_growth _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.base_change_compatibility_map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_loc_16558
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext h1 h_loc_16558
  obtain ⟨κ, _, c, d, A, -, hc, h_loc_23078, h_loc_8034, h_arg_10555⟩ := projective_point_specialization hG hT torsion_points S h_le_3330 hr int_109 Ω hy h_arg_1823 uniform_points_of_torsion_orbit_sum hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have h_analytic_54 : Ψ.BaseChangeCompatibility fun l => aeval ξ (a l) := by simpa only [ha, aeval_sum_specialization] using h_arg_10555
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact h_analytic_54.local_factor_congruence (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have h_le_6870 : g ≤ m₂ := h_le_3330.trans (hG.le_iterate_of_growth 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro h_loc_23187
    apply hl₀
    rw [ha, aeval_sum_specialization]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, h_loc_23187, map_zero]
  obtain ⟨q, definable_of_reindexed_polynomials, -, hq, h_arg_114, h_arg_8823⟩ := homogeneous_presentation_growth_bound_1 hG hT h_loc_7162 S h_le_6870 (hr.trans h_le_6870) int_109 c hc (A l₀) (h_loc_23078 l₀) hF0
  have h_ne_zero_1163 : eval definable_of_reindexed_polynomials (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval definable_of_reindexed_polynomials (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [aeval_sum_specialization]
    simpa using h_arg_8823
  have h_diff : h_loc_24140.Specialises_1 S.E (0 : S.G.FieldValuedPoint S.E) := by
    have : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials h_loc_24140 := by rw [h_loc_14030]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have h_loc_23709 : ξ o ≠ 0 := HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1.local_factor_congruence h_diff h_loc_16558 h0 (by rw [he1]; exact one_ne_zero)
  set residue_family_point : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with h_loc_7612
  have h_loc_20981 : h_loc_24140.BaseChangeCompatibility residue_family_point := h_loc_16558.smul (inv_ne_zero h_loc_23709)
  have h_loc_15236 : residue_family_point o = 1 := by simp [h_loc_7612, h_loc_23709]
  have h_loc_10434 : Ψ.BaseChangeCompatibility fun l => aeval residue_family_point (a l) := by
    have h1 : (fun l => aeval residue_family_point (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [h_loc_7612, aeval_smul_of_is_homogeneous (h_loc_8034 l)]
      rfl
    rw [h1]
    exact h_analytic_54.smul (pow_ne_zero _ (inv_ne_zero h_loc_23709))
  obtain ⟨j₀, i₀, degree_budget⟩ := S.G.complete S.E (0 : S.G.FieldValuedPoint S.E) q e definable_of_reindexed_polynomials h0 hq
  set cartier_operator_of_perfect_field : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e definable_of_reindexed_polynomials) (S.G.law j₀ i) with h_loc_4405
  have h_loc_18749 : (0 - q).BaseChangeCompatibility cartier_operator_of_perfect_field := S.G.sound S.E (0 : S.G.FieldValuedPoint S.E) q e definable_of_reindexed_polynomials h0 hq j₀ i₀ degree_budget
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.FieldValuedPoint S.E) (0 - q) e cartier_operator_of_perfect_field h0 h_loc_18749
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (cartier_operator_of_perfect_field i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e cartier_operator_of_perfect_field) (S.G.law j₁ l) := fun l => by
    have h := aeval_sum_variables (R := S.E) cartier_operator_of_perfect_field (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have h_loc_5649 : q.BaseChangeCompatibility fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).BaseChangeCompatibility fun l => aeval (Sum.elim e cartier_operator_of_perfect_field) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.FieldValuedPoint S.E) (0 - q) e cartier_operator_of_perfect_field h0 h_loc_18749 j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, h_mem_1062, hwx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hq h_loc_5649
  obtain ⟨h_loc_13699, h_loc_2950⟩ := chart_compatible_base_change S int_109.1 int_109.2.1 hgen h_loc_8499 Ω q
  have h_lt_290 : (S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_loc_24140).BaseChangeCompatibility
      fun l => aeval residue_family_point (w l) := by
    rw [h_loc_2950]
    have eva_108 : aeval residue_family_point (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact core_hypothesis_2.hom_103 S h_loc_20981 h0 h_loc_15236 he1 h_diff h')
    have hc' : (S.const Ω (0 - q)).BaseChangeCompatibility fun i => algebraMap S.E Ω (cartier_operator_of_perfect_field i) :=
      S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_loc_18749
    have h1 : (h_loc_24140 - S.const Ω (0 - q)).BaseChangeCompatibility
        fun l => aeval (Sum.elim residue_family_point fun i => algebraMap S.E Ω (cartier_operator_of_perfect_field i)) (S.G.law j₁ l) :=
      S.G.sound Ω h_loc_24140 _ residue_family_point _ h_loc_20981 hc' j₁ i₁ (by rw [← aeval_sum_variables]; exact eva_108)
    have h2 : h_loc_24140 - S.const Ω (0 - q) = h_loc_24140 + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, aeval_sum_variables] using h1
  have h_loc_21656 := core_hypothesis_2.base_change_restrict_scalars S h_loc_20981 (h_loc_13699 : Ω →ₐ[S.E] Ω) h_lt_290 h_loc_8034 h_loc_10434
  obtain ⟨J₀, h_loc_22654, -, h_arg_1997⟩ := core_hypothesis_2.exists_specialization_chart S h_loc_20981 h_loc_15236 h0 he1 h_diff
  have h_ne_zero_1148 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [homogeneous_eval_bind_smul hwx (h_loc_8034 l₀)]
    exact mul_ne_zero (pow_ne_zero _ h_mem_1062) h_ne_zero_1163
  obtain ⟨h_loc_9646, h_arg_11744, h_arg_2964⟩ := h_loc_22654 _ _ h_loc_21656 l₀ (hΛ l₀) h_ne_zero_1148
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with wed_100
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E h_loc_9646 h_loc_9646 v v h_arg_11744 h_arg_11744
  have h_loc_20426 : (h_loc_9646 - h_loc_9646).BaseChangeCompatibility fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E h_loc_9646 h_loc_9646 v v h_arg_11744 h_arg_11744 j₂ i₂ hj₂
  rw [sub_self] at h_loc_20426
  obtain ⟨μ₀, hμ₀, h_le_3748⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h0 h_loc_20426
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e cartier_operator_of_perfect_field) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [wed_100]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [aeval_sum_specialization]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim definable_of_reindexed_polynomials e)) with hW
  obtain ⟨U, h_mem_1589, h_loc_8730, h_loc_5077⟩ := frame_bound_of_trdeg S hS h_le_6870 (by omega) c A h_loc_23078 j₀ j₁ j₂ definable_of_reindexed_polynomials e cartier_operator_of_perfect_field v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (cartier_operator_of_perfect_field i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [aeval_sum_specialization]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (aeval_sum_variables cartier_operator_of_perfect_field _ x).symm
    · rfl
  have h_mem_1269 : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := h_loc_5077 S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun h_le_3748 l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨filtered_power_submodule, h_arg_12250, h_le_2835⟩ := h_loc_8730 o
  have h_loc_7493 : aeval W filtered_power_submodule = μ₀ := by rw [h_le_2835, h_mem_1269 o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have h_le_4608 : m₂ ≤ M := hG.le_iterate_of_growth 8 m₂
  have h_loc_7546 : ∀ l, Exceptional_1 M fun _ : Unit => e l := by
    intro l
    have h := exceptional_point_base_change hG hT hS (h_le_6870.trans (hG.le_iterate_of_growth 6 m₂)) hq h_arg_114 he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, Exceptional_1 M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, h_loc_15469, h_loc_16723⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, h_loc_15469.mono (h_le_6870.trans h_le_4608), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [h_loc_16723, map_zero] at h1
      exact h1
    · exact (hc i).mono h_le_4608
    · exact (h_arg_114 i).mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
    · exact h_loc_7546 i
  have analytic_differentiability_13 : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.le_iterate_of_growth 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.add_two_le_majorant_1 m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.pow_le_iterate_succ_of_prime_power_window h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.thousand_le_majorant m₂)
    exact (hG.mat_101 h4 h3).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (h_le_6870.trans h_le_4608)
  obtain ⟨N, f, V₀, h_ne_zero_1096, h_ne_zero_128, hfh, h_diff_37⟩ := exceptional_polynomial_substitution_bound hG hT W hWs U (fun l => (h_mem_1589 l).mono analytic_differentiability_13) hrM
    (h_arg_12250.mono analytic_differentiability_13) (by rw [h_loc_7493]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := h_diff_37 S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W filtered_power_submodule)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', h_loc_7493, h_mem_1269 l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω h_loc_9646 with hΦ
  have h_loc_4969 : (S.const Ω h_loc_9646).BaseChangeCompatibility fun m => algebraMap S.E Ω (v m) :=
    S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_arg_11744
  have h_loc_13131 : ∀ l, aeval (Sum.elim residue_family_point fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval residue_family_point (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := h_loc_5077 Ω residue_family_point l
    rw [hinner Ω residue_family_point] at h
    exact h
  have hUo : aeval (Sum.elim residue_family_point fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval residue_family_point (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [aeval_sum_specialization]
      exact h'
    have h2 := core_hypothesis_2.hom_103 S h_loc_20981 h0 h_loc_15236 he1 h_diff h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := aeval_sum_specialization (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, h_mem_1269 o, he1, mul_one] at h2
    exact hμ₀ h2
  have h_le_1160 : Φ.BaseChangeCompatibility fun l =>
      aeval (Sum.elim (fun m => aeval residue_family_point (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ h_loc_21656 h_loc_4969 j₂ o (by rw [← h_loc_13131]; exact hUo)
  have h_loc_7081 : Φ.BaseChangeCompatibility fun l => aeval residue_family_point (f l) := by
    have h1 : (fun l => aeval residue_family_point (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval residue_family_point (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [h_diff_37 Ω residue_family_point h_loc_15236 l, h_loc_7493, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact h_loc_13131 l
    rw [h1]
    exact h_le_1160.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have h_loc_6041 := field_point_map_preserves_membership S (H : Set (S.G.FieldValuedPoint S.E)) (h_loc_13699 : Ω →ₐ[S.E] Ω) nonvanishing_on_closed_ball_of_frequently
  have h_loc_18720 : S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • h_loc_24140 - Ψ) =
      n • h_loc_24140 + n • S.const Ω q - S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, h_loc_2950, smul_add]
  set X₁ := S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • h_loc_24140 - n • S.const Ω q with hX₁
  have h_loc_11728 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) X₁ := by
    have h1 := valued_point_condition.ScalarTowerExtensions.subgroup_point_specialization S H
      (constant_point_specialization S (H : Set (S.G.FieldValuedPoint S.E)) (K := Ω) H.zero_mem) h_loc_6041
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • h_loc_24140 - Ψ) = X₁ := by
      rw [h_loc_18720, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have h_loc_19782 := exists_compatible_field_point_1 h_loc_22654 h_loc_20981 h0 (hΛ o) he1
  have h_le_6852 := exists_compatible_field_point_3 h_loc_22654 q
  have hJX : (X₁, h_loc_9646 - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem h_arg_2964 (J₀.nsmul_mem h_loc_19782 n)) (J₀.nsmul_mem h_le_6852 n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : h_loc_9646 - n • q ∈ H := specialization_of_field_point hH h_loc_11728 (h_arg_1997 _ _ hJX)
  have h_loc_17419 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (Φ - n • h_loc_24140) := by
    have h1 := valued_point_condition.ScalarTowerExtensions.subgroup_point_specialization S H h_loc_11728
      (constant_point_specialization S (H : Set (S.G.FieldValuedPoint S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (h_loc_9646 - n • q) = Φ - n • h_loc_24140 := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_loc_24140 = h_loc_24140 + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, h_ne_zero_788⟩ := chart_compatible_base_change S int_109.1 int_109.2.1 hgen h_loc_8499 Ω s
    refine ⟨σs, h_ne_zero_788, ?_⟩
    have h_loc_20741 : S.G.map S.homogeneous ((h_loc_13699.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_loc_24140 = h_loc_24140 - S.const Ω q := by
      have h := core_hypothesis_2.map_symm_map_point S h_loc_13699 h_loc_24140
      rw [h_loc_2950, map_add, core_hypothesis_2.witt_hom_map_const] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((h_loc_13699.trans (σs.trans h_loc_13699.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_loc_24140 = h_loc_24140 + S.const Ω s := by
      rw [core_hypothesis_2.field_point_map_trans, h_loc_2950, core_hypothesis_2.field_point_map_trans, map_add, h_ne_zero_788, core_hypothesis_2.witt_hom_map_const, map_add,
        map_add, h_loc_20741, core_hypothesis_2.witt_hom_map_const, core_hypothesis_2.witt_hom_map_const]
      abel
    have h := hinv _ s hs hconj
    simp only [core_hypothesis_2.field_point_map_trans] at h
    have h' := congrArg (S.G.map S.homogeneous ((h_loc_13699 : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [core_hypothesis_2.homogeneous_map_symm_cancel] at h'
    rw [hΦ, map_sub, h', core_hypothesis_2.witt_hom_map_const]
  have h_diff_65 : bounded_exceptional_finset M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact h_loc_7546 l
  have h_loc_10340 := h_ne_zero_1096.homogeneous_ideal_linear_specialization h_diff_65
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.lev_100 le_rfl (hG.le_iterate_of_growth 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.iterate_le_size_add_mul (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, h_loc_24140, Φ, residue_family_point, n, N, f,
    V₀ ∪ Finset.univ.image e, h_loc_20981, h_loc_15236, h_loc_14030, form_nonneg_of_mem, h_ne_zero_496, h_loc_10340.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (h_ne_zero_128 l α)⟩, hfh, hfe, h_loc_7081, h_loc_17419, hinv'⟩

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
