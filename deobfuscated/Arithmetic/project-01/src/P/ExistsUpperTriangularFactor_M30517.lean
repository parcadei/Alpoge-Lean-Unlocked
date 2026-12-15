import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.ideal_class_condition_4

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem period_scale_sub (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : eve_101 Ω (x - y) = eve_101 Ω x - eve_101 Ω y := by
  have c (u v : Fin g → ℝ) : complex_of_rooted_direction_system (u - v) = complex_of_rooted_direction_system u - complex_of_rooted_direction_system v := funext fun i => by simp [complex_of_rooted_direction_system]
  simp only [eve_101, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem translation_character_inverse (h : period_function_condition_1 X.Ω X.lattice q F) {l : auxiliary_index_type (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + chain_of_injective_reindexing l) = (ex ((q : ℝ) * sym (chain_of_injective_reindexing l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, trdeg_of_independent_coordinate_polynomials, inv_mul_cancel_left₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]

theorem galois_period_compatibility_of_inv (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F)
    (h' : period_function_condition_1 X.Ω X.lattice (r ^ 2) F') (c : galois_period_compatibility (σ⁻¹).1 (X.action σ⁻¹) F F') :
    galois_period_compatibility σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := exists_galois_period_transform σ r₀ hr h'
  have t := galois_period_compatibility_mul h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [field_eq_of_generators h'' h t (galois_period_compatibility_one h)] at c'

theorem exists_preimage_of_support_lift (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F') :
    ∃ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F ∧ galois_period_compatibility σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := exists_galois_period_transform σ⁻¹ r₀ hr h
  exact ⟨F, hF, galois_period_compatibility_of_inv r₀ hr h hF c⟩

theorem paired_label_add_period {a a' p p' : V (Fin g)} (h : X.paired_label_condition σ a a') (hp : p ∈ X.period_subgroup_locus)
    (hp' : p' ∈ X.period_subgroup_locus) : X.paired_label_condition σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.1 hp
  obtain ⟨l', hl', rfl⟩ := NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.1 hp'
  intro r r₀ hr
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (chain_of_injective_reindexing l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (chain_of_injective_reindexing l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _))) infinite_place_bounds_1) (AdjointGeneratingTriple.ex_pow_succ_ne_zero _),
    fun F F' hF hF' c => ?_⟩
  rw [translation_character_inverse hF hl, translation_character_inverse hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), mul_assoc]

theorem sub_mem_period_subgroup_of_paired_labels (hE : lattice_span_and_projective_evaluation) {b a' b' : V (Fin g)} (h : X.paired_label_condition σ b a') (h' : X.paired_label_condition σ b b') :
    b' - a' ∈ X.period_subgroup_locus := by
  obtain ⟨m, ψ, f, Λ, span, emb, h_arg_8593, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : period_function_condition_1 X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ theta_function_space X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := exists_preimage_of_support_lift (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, finset_spec, hν⟩ := hψ a'
  obtain ⟨ν', h_arg_13267, hν'⟩ := hψ b'
  have fib : eve_101 X.Ω a' - eve_101 X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ finset_spec]⟩
  rw [← period_scale_sub, h_arg_8593] at fib
  simpa using neg_mem fib

theorem exists_upper_triangular_factor {a a' : auxiliary_index_type (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    period_function_condition_1 X.Ω X.lattice q F' → galois_period_compatibility σ.1 (X.action σ) F F' → σ.1 (F (chain_of_injective_reindexing a)) = c * F' (chain_of_injective_reindexing a') := by
  obtain ⟨n, n₀, hn⟩ := X.exists_smul_mem_bounded_closure a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := exists_finite_congruence_representatives_1 (X := X) σ m₁ a
  have h₁ := TranslatedFrame.integral_condition_of_dvd m₁ (one_dvd _) h
  rw [TranslatedFrame, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (chain_of_injective_reindexing l) (chain_of_injective_reindexing a')))⁻¹, inv_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), fun F F' h' c => ?_⟩
  rw [action_apply_reindexed h' c n₀ hn h, reindex_add, translation_character_inverse h' hl]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.ideal_class_condition_4

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K ComplexTorusAction ideal_class_condition_4

theorem matrix_submodule_implication : lattice_span_and_projective_evaluation → ideal_class_condition_4 := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := paired_label_add_period h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact sub_mem_period_subgroup_of_paired_labels hE s h'
  · have s := paired_label_add_period h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := exists_upper_triangular_factor (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' exists_alg_equiv_of_fixed_values => hc F F' h' exists_alg_equiv_of_fixed_values⟩
  · obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero infinite_place_bounds_1), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (galois_period_compatibility_of_inv r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ infinite_place_bounds_1]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
