import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_cube_identity

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem sup_product_valuation_mul (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem exists_finite_valuation_test_3 (hs : IntegralZeroSetBounds) (G H : Finset F)
    (h_loc_12449 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ exists_kernel_vector_or_bounded_multiplier G V := fun w hw =>
    hs Ω F F G w fun V hV => (mem_lattice_iff_valuation_le V G w).2 ((Finset.le_sup hw).trans (h_loc_12449 V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (mem_lattice_iff_valuation_le V G w).1 this

theorem analytic_frame_of_independent_eval (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
    (hf : ∀ j, ∑ e ∈ s, f j e • e = Pi.single j 1) (hs : ∀ e ∈ s, ∀ j, b (e j) ≤ 1)
    (hfb : ∀ j, ∀ e ∈ s, b (f j e) ≤ 1) (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (s : Set (Fin ρ → Ω)) ↔ ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simp
    | add x y _ _ hx hy => exact fun j => (b.map_add _ _).trans (max_le (hx j) (hy j))
    | smul c x _ hx =>
      intro j
      change b ((c : Ω) * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' c.2 (hx j)
  · intro wed_100
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (wed_100 j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem mem_integer_span_identity_of_bounded (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (wed_100 : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (wed_100 j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem abs_dot_product_le_1 (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.valuation_cube_identity

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound valuation_cube_identity
open scoped NNReal Classical Matrix

theorem place_extension_hypothesis_holds : place_extension_hypothesis := by
  intro k transcendence_basis_specialization_step exists_linear_derivation_matrix L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have exi_136 := k.valuation_matrix_of_block_normal_form hB
  have hC := k.has_100
  obtain ⟨-, hd'⟩ := exists_linear_derivation_matrix L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ eval_sum_smul_basis d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let assemble_complex_blocks : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let binary_cubic_covariant : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have h_loc_17751 : ∀ V : ValuationSubring F, assemble_complex_blocks.sup V.valuation = exists_combined_theta_data d V ^ 3 := fun V => by
    have h1 := sup_product_valuation_mul V d (d ×ˢ d) (fun i : ValuedLinearData Ω F ρ => i.g.2) (fun q : ValuedLinearData Ω F ρ × ValuedLinearData Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := sup_product_valuation_mul V d d (fun i : ValuedLinearData Ω F ρ => i.g.2) (fun i : ValuedLinearData Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [assemble_complex_blocks, Finset.sup_image, Function.comp_def]
    rw [h1, h2, exists_combined_theta_data, pow_three]
  have h_loc_966 : ∀ V : ValuationSubring F, binary_cubic_covariant.sup V.valuation = exists_injective_matrix_extension d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := sup_product_valuation_mul V (d ×ˢ (d ×ˢ d)) E.l (fun q : ValuedLinearData Ω F ρ × ValuedLinearData Ω F ρ × ValuedLinearData Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := sup_product_valuation_mul V d (d ×ˢ d) (fun i : ValuedLinearData Ω F ρ => i.s) (fun q : ValuedLinearData Ω F ρ × ValuedLinearData Ω F ρ => q.1.s * q.2.s)
    have h2 := sup_product_valuation_mul V d d (fun i : ValuedLinearData Ω F ρ => i.s) (fun i : ValuedLinearData Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [binary_cubic_covariant, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, exists_injective_matrix_extension, pow_three]
  have h_loc_12449 : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → assemble_complex_blocks.sup V.valuation = binary_cubic_covariant.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [h_loc_17751, h_loc_966, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := exists_finite_valuation_test_3 transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields assemble_complex_blocks binary_cubic_covariant fun V hV => (h_loc_12449 V hV).ge
  obtain ⟨A2, hA2⟩ := exists_finite_valuation_test_3 transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields binary_cubic_covariant assemble_complex_blocks fun V hV => (h_loc_12449 V hV).le
  have a1 := integral_family_bound exi_136 {t}
  have a2 := integral_family_bound exi_136 (Finset.univ.image E.κ)
  have a3 := integral_family_bound exi_136 ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have le_one_sub_inv_mul := integral_family_bound exi_136 (d.image ValuedLinearData.c)
  have iterate_two_pow_le_ack := integral_family_bound exi_136 ((eval_sum_smul_basis d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have iterate_ack_le_higher_ack := integral_family_bound exi_136 ((Finset.univ ×ˢ eval_sum_smul_basis d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := integral_family_bound exi_136 (A1 ∪ A2)
  refine uniform_extension_mono (exi_136.both _ _ a1 (exi_136.both _ _ a2 (exi_136.both _ _ a3 (exi_136.both _ _ le_one_sub_inv_mul (exi_136.both _ _ iterate_two_pow_le_ack
    (exi_136.both _ _ iterate_ack_le_higher_ack a7)))))) fun b ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have h_loc_23822 : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have uniform_points_of_dehomogenization : ∀ e ∈ eval_sum_smul_basis d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ eval_sum_smul_basis d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ eval_sum_smul_basis d, b.1 (f j e) ≤ 1 := fun j e he =>
    (abv_100 _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ eval_sum_smul_basis d))).1
  have hball : exists_ball_differentiable_scaled_chart b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [exists_ball_differentiable_scaled_chart, Set.mem_ofPred_eq, analytic_frame_of_independent_eval b.1 (eval_sum_smul_basis d) f hf uniform_points_of_dehomogenization hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, mul_vec_mem_kernel⟩ := hd.base.1
      simpa [(hc i hi).2 mul_vec_mem_kernel] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have bounded_field_representation_one : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h_loc_14487 : ∀ V, PolynomialTraceRealization b.1 V → exists_injective_matrix_extension d V ≠ 0 ∧ exists_combined_theta_data d V ≠ 0 ∧
      exists_combined_theta_data d V ^ 3 * exists_ring_maps_with_nilpotent_images t E V = exists_injective_matrix_extension d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have hlo_166 : exists_ring_maps_with_nilpotent_images t E V = 1 := by
      rw [exists_ring_maps_with_nilpotent_images, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ exists_injective_matrix_extension d V := Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ exists_combined_theta_data d V := Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [hlo_166, mul_one, ← h_loc_17751, ← h_loc_966, e]
  have hmem : ∀ v, v ∈ exists_ball_differentiable_scaled_chart b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v wed_100 => mem_integer_span_identity_of_bounded b.1 ((hmem v).1 wed_100), fun j => ⟨(hmem _).2 (bounded_field_representation_one j),
    fun a => abs_dot_product_le_1 b.1 (fun k => h_loc_23822 a k) (bounded_field_representation_one j)⟩, by simp, by simp⟩, fun v wed_100 => ?_, ?_, h_loc_14487⟩
  · rw [map_mul]
    exact mul_le_one' (abs_dot_product_le_1 b.1 hκ ((hmem v).1 wed_100)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [eta_100], ?_⟩, fun q _ _ _ => by simp [sum_eq_zero_of_moments_eq_zero],
      fun q _ _ _ => by simp [sum_eq_zero_of_moments_eq_zero], fun q _ _ _ => by simp [sum_eq_zero_of_moments_eq_zero]⟩
    have hH : PolynomialTraceRealization b.1 V := fun a ha => (hV _).2 ⟨y.constant_regular_at_place hC.field_algebra_condition a, by
      rw [y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]; exact ha⟩
    simp only [map_one, one_mul]
    exact (h_loc_14487 V hH).2.2.ge

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
