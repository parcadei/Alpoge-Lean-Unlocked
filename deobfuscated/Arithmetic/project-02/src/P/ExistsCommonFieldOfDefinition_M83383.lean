import P.PolynomialConditionOfAbsoluteCompatibi_M98970
import P.NumberFieldExtensionConditionHolds_M46365

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height
open w_arith.dyadic_derivation_condition.FinitePlaces_1 w_arith.dyadic_derivation_condition.AlgebraicPoint

namespace w_arith.ValuedFieldExtensions_1

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : ProjectiveImageCriterion L K}

theorem projective_image_specialization_condition.mem_or_inv_mem_kernel {s : FieldValuedPoint K F} {y : Fin (X.M + 1) → F} (hc : projective_image_specialization_condition X s.A s.φ y) {π : FieldValuedPoint F N}
    (hπ : dyadic_derivation_condition.LocallyScaledValuation π) {a : K} (ha : a ∈ projective_image_subfield X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have wed_100 : s.val c = 0 := (val_eq_hom_of_mem s h).trans h0
    exact ⟨mem_composite_valuation_iff.2 ⟨h, wed_100 ▸ zero_mem _⟩, by rw [comp_val_apply, wed_100, point_val_zero]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact mem_comp_or_inverse_vanishes hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem admissible_value_vector.map [DecidableEq F'] {Δ : GradedEquationFamily X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : admissible_value_vector Δ T y) :
    admissible_value_vector Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have wed_100 : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [wed_100]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((comap_valuation_lt_one_iff_2 ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (comap_valuation_lt_one_iff_2 ψ O x).1 hx, fun l => ?_⟩
    have := (comap_valuation_le_iff_7 ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem exists_common_field_of_definition [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
    ∃ (F' : IntermediateField ℚ L) (ψ : F →+* F'), (⊤ : IntermediateField ℚ F').FG ∧
      (∀ a, algebraMap F' L (ψ a) = algebraMap F L a) ∧ ∀ a ∈ A, a ∈ Set.range (algebraMap F' L) := by
  classical
  obtain ⟨s, hs⟩ := hF
  let F' := IntermediateField.adjoin ℚ ((A ∪ s.image (algebraMap F L) : Finset L) : Set L)
  have hmem : ∀ a, algebraMap F L a ∈ F' := fun a => by
    have hle : IntermediateField.adjoin ℚ (s : Set F) ≤ F'.comap (algebraMap F L).toRatAlgHom :=
      IntermediateField.adjoin_le_iff.2 fun c hc => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    exact hle (hs ▸ trivial)
  exact ⟨F', (algebraMap F L).codRestrict F' hmem,
    (IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 ⟨_, rfl⟩), fun _ => rfl, fun a ha =>
      ⟨⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_union_left _ ha))⟩, rfl⟩⟩

theorem number_field_valuation_extension_3 : field_of_definition_bound := by
  classical
  intro smooth h_arg_9910 complex_coordinate_domain L K _ _ _ _ X Δ p m E Y τ f h_loc_1637 h_loc_16582 hlo_133
  obtain ⟨r, t, BoundedCentralizerWitness, G₀, -, hT₀, hrel⟩ := polynomial_condition_of_absolute_compatibility h_arg_9910 L K X Δ p m E τ f (Finset.univ.image Y.x) h_loc_16582 hlo_133
  obtain ⟨G, g, hG, h_loc_18931, hbo⟩ := complex_coordinate_domain L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X h_loc_1637
  let aeval_congruence_differentiability_condition : Finset K := BoundedCentralizerWitness ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun symmetric_lift_of_box : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn symmetric_lift_of_box.1 symmetric_lift_of_box.2))
  obtain ⟨A₁, hA₁⟩ := h_arg_9910 L K (Set.range X.x) aeval_congruence_differentiability_condition
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        projective_polynomial_image_condition X Y G {y | admissible_value_vector Δ T y} by
    refine ⟨G, g, hG, h_loc_18931, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := exists_common_field_of_definition hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, admissible_value_vector.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T h_loc_3372 hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_20176 : ∀ a ∈ aeval_congruence_differentiability_condition, a ∈ projective_image_subfield X F := fun a ha => mem_coordinate_field_of_mem_adjoin
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.integral_comparison_eq]; trivial))
  choose transform_complex_function htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := exists_fin_transcendence_basis_of_fg h_loc_3372
  obtain ⟨h, hypersurface_complexity_bound_1, log_height_linear_family, hA⟩ := dyadic_derivation_condition.specialized_generator_log_height_bound F (Fin r') t' (T ∪ Finset.univ.image transform_complex_function)
    (fun a _ => is_algebraic_over_adjoin_transcendence_basis ht' a)
  choose ValuationPullbackBounds h_loc_1261 using hrel
  let B : ℕ → ℝ := fun d => max hypersurface_complexity_bound_1 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (ValuationPullbackBounds d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := dyadic_derivation_condition.number_field_valuation_condition_holds dyadic_derivation_condition.arithmetic_valuation_condition_is_satisfied dyadic_derivation_condition.finite_rational_functions_of_eval_height_bound
    F ι r' t' C h_loc_3372 ht'
  have h_loc_22666 : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, h_loc_22666 i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨h_loc_4582, y, hy, hmaps⟩
  obtain ⟨R, φ, center_eq_comap_1⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : FieldValuedPoint K F := ⟨R, φ⟩
  have h_loc_23425 : projective_image_specialization_condition X s.A s.φ y := center_eq_comap_1
  obtain ⟨h_ne_zero_368, h_arg_12486, h_loc_2708⟩ := hbo F R φ y Q.rep hy.1 center_eq_comap_1 hmaps h_loc_4582
  have h_mem_1012 : ∀ a ∈ G₀, (a : K) ∈ projective_image_subfield X F := fun a ha => h_loc_20176 _ (by simp [aeval_congruence_differentiability_condition, ha])
  have h_loc_12084 : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => h_arg_12486 a ha (h_mem_1012 a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = transform_complex_function i := fun i => htF i ▸ (h_loc_23425.constant_mem_and_eval (transform_complex_function i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => transform_complex_function i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ h_arg_12037 h_loc_5308 i
    have hL := log_abs_number_field_discr_nonneg_1 N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_loc_5308 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ hypersurface_complexity_bound_1 * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : hypersurface_complexity_bound_1 * (d + H) ≤ max hypersurface_complexity_bound_1 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right hypersurface_complexity_bound_1 0)
      calc X ≤ max hypersurface_complexity_bound_1 0 * (d + H) := hX.trans h1
        _ ≤ max hypersurface_complexity_bound_1 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image transform_complex_function, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha h_arg_398 =>
      hB _ (hA N π h_arg_12037 hinv a (Set.mem_insert_of_mem _ ha) h_arg_398)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_mem_292 : ∀ c ∈ T, c ∈ π.A := fun c hc => h_loc_5308 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := h_loc_1261 d N (comp π s) (T.image π.val) rfl
        (fun a ha => h_loc_23425.mem_or_inv_mem_kernel hπ (h_loc_20176 a (by simp [aeval_congruence_differentiability_condition, ha])))
        (fun a ha => mem_composite_valuation_iff.2 ⟨h_loc_12084 a ha, h_loc_5308 (Sum.inl ⟨a, ha⟩)⟩)
        (rat_cast_mem_comp (k := F) hπ fun c => (h_loc_23425.constant_mem_and_eval c).2)
        (fun w hw => number_field_extension_condition_holds_1 L K X Δ F N s π y T w h_loc_23425 hy hπ
          (fun j l => h_loc_20176 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨h_mem_292 c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [comp_val_apply, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (transform_complex_function i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (transform_complex_function i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (h_loc_5308 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_mem_292 c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (transform_complex_function i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (transform_complex_function i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ ValuationPullbackBounds d * (1 + ℓ + ∑ i, logHeight₁ (π.val (transform_complex_function i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (ValuationPullbackBounds d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (transform_complex_function i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (ValuationPullbackBounds d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (ValuationPullbackBounds d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_loc_5308 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (h_loc_5308 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π h_arg_12037 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := h_loc_2708 i (h_mem_1012 _ (h_loc_22666 i))
      rw [Pi.smul_apply, smul_eq_mul, val_eq_hom_of_mem s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq h_ne_zero_368.isUnit]

end w_arith.ValuedFieldExtensions_1
