import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.paired_label_condition_sub

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (auxiliary_index_type (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' group_eq h_arg_3772 : V (Fin g) → ℂ}

def exists_hermitian_quadratic_potential (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure ConjugateTorusForms (X : ComplexTorusAction g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : period_function_condition_1 X.Ω X.lattice q F
  weight_pairing_identity : period_function_condition_1 X.Ω X.lattice q F'
  conj : galois_period_compatibility σ.1 (X.action σ) F F'

theorem four_factor_product_expansion (c : ℝ) (y : V (Fin g)) :
    (fun x => exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ x y) = trdeg_of_independent_coordinate_polynomials c y F₁ * trdeg_of_independent_coordinate_polynomials c y F₂ * (trdeg_of_independent_coordinate_polynomials c (-y) G₁ * trdeg_of_independent_coordinate_polynomials c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← AdjointGeneratingTriple.determinant_product_equations_add, AdjointGeneratingTriple.sym_neg_left]
    push_cast
    ring_nf
    exact AdjointGeneratingTriple.ex_zero_2
  simp only [exists_hermitian_quadratic_potential, trdeg_of_independent_coordinate_polynomials, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem differentiable_point_germ_mul_1 {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : DifferentiablePointGerm Ω c F) (h' : DifferentiablePointGerm Ω c' G) : DifferentiablePointGerm Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, AdjointGeneratingTriple.determinant_product_equations_add]
  ring

theorem period_condition_fourfold_product (h_mem_2487 : Adj_101 Ω) (h₁ : period_function_condition_1 Ω L q F₁) (h₂ : period_function_condition_1 Ω L q F₂)
    (h₃ : period_function_condition_1 Ω L q G₁) (h₄ : period_function_condition_1 Ω L q G₂) (y : V (Fin g)) :
    period_function_condition_1 Ω L (4 * q) fun x => exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ x y := by
  have integral_of_derivation_valuation_bounds : DifferentiablePointGerm Ω ((4 * q : ℕ) : ℝ) fun x => exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ x y := by
    rw [four_factor_product_expansion (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact differentiable_point_germ_mul_1 (differentiable_point_germ_mul_1 (h₁.1.trdeg_of_independent_coordinate_polynomials h_mem_2487 y) (h₂.1.trdeg_of_independent_coordinate_polynomials h_mem_2487 y)) (differentiable_point_germ_mul_1 (h₃.1.trdeg_of_independent_coordinate_polynomials h_mem_2487 (-y)) (h₄.1.trdeg_of_independent_coordinate_polynomials h_mem_2487 (-y)))
  refine ⟨integral_of_derivation_valuation_bounds, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [trdeg_of_independent_coordinate_polynomials] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (chain_of_injective_reindexing l) (x + y) + sym (chain_of_injective_reindexing l) (x - y) = 2 * sym (chain_of_injective_reindexing l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (chain_of_injective_reindexing l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (chain_of_injective_reindexing l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (chain_of_injective_reindexing l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (chain_of_injective_reindexing l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (chain_of_injective_reindexing l) (x - y) : ℝ) : ℂ))) := by
    rw [← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [exists_hermitian_quadratic_potential]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + chain_of_injective_reindexing l + y = x + y + chain_of_injective_reindexing l by abel,
    show x + chain_of_injective_reindexing l - y = x - y + chain_of_injective_reindexing l by abel]
  ring

theorem hermitian_potential_section_bound (h_mem_2487 : Adj_101 Ω) (h₁ : period_function_condition_1 Ω L q F₁) (h₂ : period_function_condition_1 Ω L q F₂)
    (h₃ : period_function_condition_1 Ω L q G₁) (h₄ : period_function_condition_1 Ω L q G₂) (x : V (Fin g)) :
    period_function_condition_1 Ω L (4 * q) fun y => exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ x y) = fun y => exists_hermitian_quadratic_potential F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [exists_hermitian_quadratic_potential, add_comm x y, neg_sub]
  rw [e]
  exact period_condition_fourfold_product h_mem_2487 h₁ h₂ h₃.period_function_neg h₄.period_function_neg x

theorem translated_frame_neg {u : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ L)} {n : ℕ} {t t' : auxiliary_index_type (Fin g)} (h : TranslatedFrame u n t t') :
    TranslatedFrame u n (-t) (-t') := by
  rw [TranslatedFrame, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem translated_frame_torsion {X : ComplexTorusAction g k Γ} {σ : Γ} (p₁ : ConjugateTorusForms X σ q F₁ F₁') (p₂ : ConjugateTorusForms X σ q F₂ F₂')
    (p₃ : ConjugateTorusForms X σ q G₁ group_eq) (p₄ : ConjugateTorusForms X σ q G₂ h_arg_3772) {n : ℕ} {t t' : auxiliary_index_type (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : TranslatedFrame (X.action σ) (2 * n) t t') :
    galois_period_compatibility σ.1 (X.action σ) (fun x => exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ x (chain_of_injective_reindexing t)) fun x => exists_hermitian_quadratic_potential F₁' F₂' group_eq h_arg_3772 x (chain_of_injective_reindexing t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have exi_136 := translated_frame_neg m
  have r : chain_of_injective_reindexing (-t) = -chain_of_injective_reindexing t := map_neg matrix_to_period t
  have r' : chain_of_injective_reindexing (-t') = -chain_of_injective_reindexing t' := map_neg matrix_to_period t'
  rw [four_factor_product_expansion (q : ℝ) (chain_of_injective_reindexing t), four_factor_product_expansion (q : ℝ) (chain_of_injective_reindexing t'), ← r, ← r']
  exact galois_period_compatibility_mul_1 (galois_period_compatibility_mul_1 (galois_period_height_transfer p₁.weight_pairing_identity p₁.conj n₀ ht m)
      (galois_period_height_transfer p₂.weight_pairing_identity p₂.conj n₀ ht m))
    (galois_period_compatibility_mul_1 (galois_period_height_transfer p₃.weight_pairing_identity p₃.conj n₀ hn exi_136) (galois_period_height_transfer p₄.weight_pairing_identity p₄.conj n₀ hn exi_136))

theorem conjugate_torus_forms_translate {X : ComplexTorusAction g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.paired_label_condition σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' group_eq h_arg_3772 (n : ℕ) (t t' : auxiliary_index_type (Fin g)),
      ConjugateTorusForms X σ (r ^ 2) F₁ F₁' → ConjugateTorusForms X σ (r ^ 2) F₂ F₂' → ConjugateTorusForms X σ (r ^ 2) G₁ group_eq → ConjugateTorusForms X σ (r ^ 2) G₂ h_arg_3772 →
        n ≠ 0 → n • t ∈ X.lattice → TranslatedFrame (X.action σ) (2 * n) t t' →
          σ.1 (exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ a (chain_of_injective_reindexing t)) = κ * exists_hermitian_quadratic_potential F₁' F₂' group_eq h_arg_3772 a' (chain_of_injective_reindexing t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, infinite_place_bounds_1, fun F₁ F₂ G₁ G₂ F₁' F₂' group_eq h_arg_3772 n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (period_condition_fourfold_product X.exi_130 p₁.form p₂.form p₃.form p₄.form _)
    (period_condition_fourfold_product X.exi_130 p₁.weight_pairing_identity p₂.weight_pairing_identity p₃.weight_pairing_identity p₄.weight_pairing_identity _) (translated_frame_torsion p₁ p₂ p₃ p₄ n₀ ht m)

theorem conjugate_torus_forms_transfer {X : ComplexTorusAction g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.paired_label_condition σ a a')
    (hb : X.paired_label_condition σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' group_eq h_arg_3772,
      ConjugateTorusForms X σ (r ^ 2) F₁ F₁' → ConjugateTorusForms X σ (r ^ 2) F₂ F₂' → ConjugateTorusForms X σ (r ^ 2) G₁ group_eq → ConjugateTorusForms X σ (r ^ 2) G₂ h_arg_3772 →
        σ.1 (exists_hermitian_quadratic_potential F₁ F₂ G₁ G₂ a b) = K * exists_hermitian_quadratic_potential F₁' F₂' group_eq h_arg_3772 a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := conjugate_torus_forms_translate ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ infinite_place_bounds_1, fun F₁ F₂ G₁ G₂ F₁' F₂' group_eq h_arg_3772 p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := hermitian_potential_section_bound X.exi_130 p₁.form p₂.form p₃.form p₄.form a
  have hP := hermitian_potential_section_bound X.exi_130 p₁.weight_pairing_identity p₂.weight_pairing_identity p₃.weight_pairing_identity p₄.weight_pairing_identity a'
  obtain ⟨h_loc_7724, h_loc_20096, c⟩ := exists_galois_period_transform σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at h_loc_20096
  have z := eq_zero_of_vanishes_on_chain X.exi_130 (h_loc_20096.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.exists_smul_mem_bounded_closure t'
    obtain ⟨t, m, exi_145⟩ := exists_translated_frame_preserving_torsion (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := exi_145 n hn
    have e₁ := action_apply_reindexed h_loc_20096 c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' group_eq h_arg_3772 n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : h_loc_7724 b' = κ * exists_hermitian_quadratic_potential F₁' F₂' group_eq h_arg_3772 a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ h_loc_20096 c, eq, mul_assoc]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.paired_label_condition_sub
