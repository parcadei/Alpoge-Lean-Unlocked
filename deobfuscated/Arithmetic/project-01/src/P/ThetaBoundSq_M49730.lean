import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.TrdegOfIndependentCoordinatePolynomial_M73764

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

namespace number_field_ideal_condition_15

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {Y : ComplexTorusAction g' k' Γ}
  {φ : Hom Y X}

theorem period_condition_comp (hφ : φ.PolarizedTorusEmbedding) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : period_function_condition_1 X.Ω X.lattice q F) : period_function_condition_1 Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := DifferentiablePointGerm.witt_filtration_finset_prod Y.exi_130 (α := Unit) (W := fun _ => X.Ω) (fun _ => X.exi_130) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [trdeg_of_independent_coordinate_polynomials, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (chain_of_injective_reindexing l) a, φ.real_reindex]
    exact e

theorem translated_frame_embedding {σ : Γ} {n : ℕ} {a a' : auxiliary_index_type (Fin g')} (h : TranslatedFrame (Y.action σ) n a a') :
    TranslatedFrame (X.action σ) n (φ.exists_bounded_rational_representation a) (φ.exists_bounded_rational_representation a') := by
  unfold TranslatedFrame
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem galois_period_compatibility_comp {σ : Γ} {F F' : V (Fin g) → ℂ} (h : galois_period_compatibility σ.1 (X.action σ) F F') :
    galois_period_compatibility σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.exists_bounded_rational_representation a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.real_reindex]
  exact hn _ (translated_frame_embedding m)

theorem paired_label_condition_map_1 (hφ : φ.PolarizedTorusEmbedding) {σ : Γ} {b b' : V (Fin g')} (h : Y.paired_label_condition σ b b') :
    X.paired_label_condition σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h r r₀ hr
  exact ⟨κ, infinite_place_bounds_1, fun F F' hF hF' c =>
    hκ _ _ (period_condition_comp hφ hF) (period_condition_comp hφ hF') (galois_period_compatibility_comp c)⟩

private theorem symplectic_pair_left_basis (x : V (Fin g')) (i : Fin g') :
    sym (chain_of_injective_reindexing ((Pi.single i 1, 0) : auxiliary_index_type (Fin g'))) x = x.2 i := by
  simp [sym, chain_of_injective_reindexing, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem symplectic_pair_right_basis (x : V (Fin g')) (i : Fin g') :
    sym (chain_of_injective_reindexing ((0, Pi.single i 1) : auxiliary_index_type (Fin g'))) x = -x.1 i := by
  simp [sym, chain_of_injective_reindexing, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem period_subgroup_of_embedding (hφ : φ.PolarizedTorusEmbedding) {x : V (Fin g')} (h : φ.real x ∈ X.period_subgroup_locus) :
    x ∈ Y.period_subgroup_locus := by
  obtain ⟨l, hl, e⟩ := (ComplexTorusAction.mem_period_lattice_iff (X := X)).1 h
  have key (a : auxiliary_index_type (Fin g')) : sym (chain_of_injective_reindexing a) x = auxiliary_polynomial_substitution_1 (φ.exists_bounded_rational_representation a) l := by
    rw [← hφ.isometry, φ.real_reindex, ← e, sym_reindex_eq_substitution]
  obtain ⟨m, hm⟩ : ∃ m : auxiliary_index_type (Fin g'), chain_of_injective_reindexing m = x := by
    refine ⟨(fun i => -auxiliary_polynomial_substitution_1 (φ.exists_bounded_rational_representation (0, Pi.single i 1)) l, fun i => auxiliary_polynomial_substitution_1 (φ.exists_bounded_rational_representation (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [chain_of_injective_reindexing, Rat.cast_neg]
      rw [← key, symplectic_pair_right_basis, neg_neg]
    · simp only [chain_of_injective_reindexing]
      rw [← key, symplectic_pair_left_basis]
  refine (ComplexTorusAction.mem_period_lattice_iff (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : chain_of_injective_reindexing (φ.exists_bounded_rational_representation m) = chain_of_injective_reindexing l := by rw [← φ.real_reindex, hm, e]
  rw [geometric_differential_injective_1 this]
  exact hl

theorem edge_data_embedding_iff (ex : ideal_class_condition) (un : ideal_class_condition_4) (hφ : φ.PolarizedTorusEmbedding) {b : V (Fin g')} :
    X.preserves_edge_data (φ.real b) ↔ Y.preserves_edge_data b := by
  refine ⟨fun h σ => ?_, fun h σ => paired_label_condition_map_1 hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.period_subgroup_locus :=
    ((un _ _ _ X σ).1 _ _ _ _ (paired_label_condition_map_1 hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.period_subgroup_locus := period_subgroup_of_embedding hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem even_theta_family_comp (hφ : φ.PolarizedTorusEmbedding) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.EvenThetaFamily r F) : Y.EvenThetaFamily r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, eval_append_rename_right, form, H, hH, the_104⟩ := h
  refine ⟨r₀, eval_append_rename_right, fun l => period_condition_comp hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := the_104 σ hσ
  exact ⟨d, d₀, fun l => galois_period_compatibility_comp (hd l)⟩

theorem theta_filter_comp_iff {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    local_function_family_bound (fun l => F l ∘ φ.real) b η ↔ local_function_family_bound F (φ.real b) η := by
  simp only [local_function_family_bound, Function.comp_apply, map_nsmul]

theorem matrix_height_embedding_iff (affine_lie_morphism_of_torsion_fixed : polarized_period_relations) (exists_uniform_power_eq : dedekind_integrality_condition_17) (hφ : φ.PolarizedTorusEmbedding) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.preserves_edge_data b) (η : ℝ) : X.period_value_model_condition (φ.real b) η ↔ Y.period_value_model_condition b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => theta_filter_comp_iff.1 (h.2 r ι _ (even_theta_family_comp hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := affine_lie_morphism_of_torsion_fixed _ _ _ X 2 two_ne_zero even_two
  refine (exists_uniform_power_eq _ _ _ Y b η hb).1 2 (FiniteRelationWitnesses (Fin g) 2) (fun l => theta_series_summand 2 X.Ω l ∘ φ.real) i₀
    (even_theta_family_comp hφ rat) (fun x => zero (φ.real x)) ?_
  exact theta_filter_comp_iff.2 (h.2 2 _ _ rat)

end number_field_ideal_condition_15

theorem theta_bound_sq : ideal_class_condition → ideal_class_condition_4 → polarized_period_relations → dedekind_integrality_condition_17 → number_field_ideal_condition_15 := by
  intro ex un affine_lie_morphism_of_torsion_fixed exists_uniform_power_eq g k Γ X g' k' Y φ b hφ
  exact ⟨number_field_ideal_condition_15.edge_data_embedding_iff ex un hφ, fun i₀ hb η => number_field_ideal_condition_15.matrix_height_embedding_iff affine_lie_morphism_of_torsion_fixed exists_uniform_power_eq hφ i₀ hb η⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
