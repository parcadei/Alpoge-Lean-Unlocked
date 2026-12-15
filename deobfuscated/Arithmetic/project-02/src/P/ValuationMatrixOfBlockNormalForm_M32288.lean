import P.WronskianValuationBounds_M38850
import P.ValuationDetLeMulProd_M89661

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valuation_matrix_product_bound (scaled_det_eq_of_mem_span : valued_matrix_condition) {k ι J : Type} [Field k] [Fintype ι] [Fintype J] (β : Valuation k ℝ≥0)
    (A : ι → J → k) (B : J → ι → k) (κ : k) (hA : ∀ i j, β (A i j) ≤ 1) (hB : ∀ j i, β (B j i) ≤ 1)
    (h : ∀ i i', β (∑ j, A i j * B j i' - if i = i' then κ else 0) < β κ) :
    ∃ σ : ι → J, Function.Injective σ ∧ ∀ i, β κ ^ Fintype.card ι ≤ β (B (σ i) i) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, Function.injective_of_subsingleton _, isEmptyElim⟩
  have shifted_commutator_sandwich_eq_zero : 0 < β κ := zero_le.trans_lt (h i₀ i₀)
  have com_109 : κ ≠ 0 := (map_ne_zero _).mp shifted_commutator_sandwich_eq_zero.ne'
  have d1 := has_valuation_rank_bound.valuation_det_eq_one β (κ⁻¹ • (Matrix.of A * Matrix.of B)) fun i i' => by
    have : (κ⁻¹ • (Matrix.of A * Matrix.of B)) i i' - (if i = i' then 1 else 0) =
        (∑ j, A i j * B j i' - if i = i' then κ else 0) / κ := by
      split_ifs <;> simp [Matrix.mul_apply, field]
    rw [this, map_div₀, div_lt_one shifted_commutator_sandwich_eq_zero]
    exact h i i'
  rw [Matrix.det_smul, map_mul, map_pow, map_inv₀, inv_pow, inv_mul_eq_one₀ (pow_pos shifted_commutator_sandwich_eq_zero _).ne'] at d1
  obtain ⟨σ, s1, s2⟩ := scaled_det_eq_of_mem_span k ι J β (.of A) (.of B) hA ((map_ne_zero β).mp (d1 ▸ (pow_pos shifted_commutator_sandwich_eq_zero _).ne'))
  rw [← d1, Matrix.det_apply] at s2
  by_contra hc
  refine s2.not_gt (β.map_sum_lt (pow_pos shifted_commutator_sandwich_eq_zero _).ne' fun π _ => ?_)
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hc ⟨σ ∘ π, s1.comp π.injective, h⟩
  have : β (∏ i, B (σ (π i)) i) < β κ ^ Fintype.card ι := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => hB _ _)).trans_lt (not_le.mp hi)
  rcases Int.units_eq_one_or π.sign with e | e <;> simpa [e] using this

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)
  {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (E : Finset S.monodromy_comparison_condition)

structure ValuedLinearFormBounds (l : ℕ → S.monodromy_comparison_condition → F →ₗ[Ω] Ω) (c : S.monodromy_comparison_condition → Ω) (g : ℕ → S.monodromy_comparison_condition → F) : Prop where
  size : ∀ β ∈ E, c β ≠ 0 ∧ b (c β) = M.v (S.adj_100 β).1 (M.par β)
  le : ∀ β ∈ E, ∀ n, ∀ φ ∈ exists_ball_differentiable_scaled_chart X b n, b (l n β φ) ≤ 1
  iff : ∀ β ∈ E, ∀ n, ∀ φ ∈ exists_ball_differentiable_scaled_chart X b n, ∀ e, b e ≤ 1 →
    (comparison_condition_at M β (φ * M.gen X β ^ n - algebraMap Ω F e) ↔ b (l n β φ - e) ≤ b (c β))
  mul : ∀ β ∈ E, ∀ n n', ∀ φ ∈ exists_ball_differentiable_scaled_chart X b n, ∀ ψ ∈ exists_ball_differentiable_scaled_chart X b n', b (l (n + n') β (φ * ψ) - l n β φ * l n' β ψ) ≤ b (c β)
  dual : ∀ β ∈ E, ∀ n ≥ 2, g n β ∈ exists_ball_differentiable_scaled_chart X b n ∧ ∀ β' ∈ E, b (l n β' (g n β) - if β' = β then 1 else 0) ≤ b (c β')

variable {X b M E} {l : ℕ → S.monodromy_comparison_condition → F →ₗ[Ω] Ω} {c : S.monodromy_comparison_condition → Ω} {g : ℕ → S.monodromy_comparison_condition → F}

omit [Algebra L Ω] in
theorem ValuedLinearFormBounds.split (h : ValuedLinearFormBounds X b M E l c g) {n : ℕ} (hn : 2 ≤ n) (hb : exists_simultaneous_valuation_witness (hom_100 b) (exists_ball_differentiable_scaled_chart X b n) ⊆ exists_ball_differentiable_scaled_chart X b n)
    {P : Finset S.monodromy_comparison_condition} (hP : P ⊆ E) (e : S.monodromy_comparison_condition → Ω) (he : ∀ β ∈ P, b (e β) ≤ 1) {φ : F} (hφ : φ ∈ exists_ball_differentiable_scaled_chart X b n) :
    φ - ∑ β ∈ P, e β • g n β ∈ exists_ball_differentiable_scaled_chart X b n ∧ ∀ β' ∈ E, b (l n β' φ - if β' ∈ P then e β' else 0) ≤ b (c β') →
      comparison_condition_at M β' ((φ - ∑ β ∈ P, e β • g n β) * M.gen X β' ^ n) := by
  have m : φ - ∑ β ∈ P, e β • g n β ∈ exists_ball_differentiable_scaled_chart X b n := hb (by
    rw [sub_eq_add_neg, ← neg_one_smul Ω]
    exact weierstrass_operator_add (mem_valuation_witness hφ) (valuation_witness_smul (by simp) (valuation_witness_sum_smul _ _ fun β hβ =>
      valuation_witness_smul (he β hβ) (mem_valuation_witness (h.dual β (hP hβ) n hn).1))))
  refine ⟨m, fun β' h' h1 => ?_⟩
  have := (h.iff β' h' n _ m 0 (by simp)).mpr (by
    have : l n β' (φ - ∑ β ∈ P, e β • g n β) - 0 = (l n β' φ - if β' ∈ P then e β' else 0) -
        ∑ β ∈ P, e β * (l n β' (g n β) - if β' = β then 1 else 0) := by
      simp [mul_sub]
    rw [this]
    refine b.map_sub_le h1 (b.map_sum_le fun β hβ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left' (he β hβ)).trans ((h.dual β (hP hβ) n hn).2 β' h'))
  simpa using this

end

def exists_valued_linear_form_bounds : Prop := local_section_principle fun _ _ _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ E, GradedOperatorExpansion S E → ∃ l c g, ValuedLinearFormBounds X b M E l c g

theorem valuation_matrix_of_block_normal_form (T : GrowthDualityHypotheses) (hb : graded_expansion_absolute_value_independence) (hI : valuation_extension_condition) (hm : PlaceAveragingData) (hx : BlockNormalForm) : exists_valued_linear_form_bounds := by
  intro L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE
  have hC := T.exists_map_of_projective_relations.has_100
  have block_diagonal_adjoint := hb L Ω F t₀ hB X b S M hM.pre
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have nd : ∀ β ∈ E, β ∈ S.filtration_data_of_injective_cast := fun β h => (Finset.mem_filter.mp (hE.1 h)).1
  choose! l l1 exists_square_decomposition_of_quartic using hm L Ω F t₀ hB X b S M hM.pre
  choose c hc using fun β : S.monodromy_comparison_condition => hM.group (S.adj_100 β).1 (M.par β)
  choose! g g1 g2 using fun n hn => hx L Ω F t₀ hB hg X b S M hM hS n hn E hE
  have exi_119 : ∀ β ∈ E, ∀ e, l β (algebraMap Ω F e) = e := fun β h e => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, l1 β (nd β h), smul_eq_mul, mul_one]
  have exists_affine_fourth_power_repr : ∀ β ∈ E, ∀ a ∈ M.Pol_101 β, b.1 (l β a) ≤ 1 := fun β hβ a h => by
    simpa using b.1.map_add_le (exists_square_decomposition_of_quartic β (nd β hβ) a h).1.le (b.valuation_algebra_map_le_one (M.ev β a))
  have count_le_succ_height_mul_pi : ∀ β ∈ E, ∀ a ∈ M.Pol_101 β, ∀ e, b.1 e ≤ 1 → (comparison_condition_at M β (a - algebraMap Ω F e) ↔ b.1 (l β a - e) ≤ b.1 (c β)) :=
    fun β hβ a h e he => by
      rw [(exists_square_decomposition_of_quartic β (nd β hβ) _ ((M.ring hC β).sub_mem h (M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β he))).2, map_sub, exi_119 β hβ, hc]
  refine ⟨fun n β => l β ∘ₗ LinearMap.mulRight Ω (M.gen X β ^ n), c, g, fun β _ => ⟨fun h => ?_, (hc β).symm⟩,
    fun β h n φ hφ => exists_affine_fourth_power_repr β h _ (((block_diagonal_adjoint n).1 φ).mp hφ β), fun β h n φ hφ => count_le_succ_height_mul_pi β h _ (((block_diagonal_adjoint n).1 φ).mp hφ β),
    fun β h n n' φ hφ ψ hψ => ?_, fun β h n hn => ⟨g1 n hn β h, fun β' h' => ?_⟩⟩
  · have := hc β
    rw [h, map_zero, map_eq_zero] at this
    simpa [this] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
  · have m := ((block_diagonal_adjoint n).1 φ).mp hφ β
    have m' := ((block_diagonal_adjoint n').1 ψ).mp hψ β
    refine (count_le_succ_height_mul_pi β h _ (((block_diagonal_adjoint _).1 _).mp ((block_diagonal_adjoint n).2.2.2 n' ⟨φ, hφ, ψ, hψ, rfl⟩) β) _
      (by simpa using mul_le_one' (exists_affine_fourth_power_repr β h _ m) (exists_affine_fourth_power_repr β h _ m'))).mp ?_
    convert (id β).2.2.1 _ _ ((id β).2.2.2.1 _ m _ ((count_le_succ_height_mul_pi β h _ m' _ (exists_affine_fourth_power_repr β h _ m')).mpr (by simp)))
      ((id β).2.2.2.1 _ (M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β (exists_affine_fourth_power_repr β h _ m')) _ ((count_le_succ_height_mul_pi β h _ m _ (exists_affine_fourth_power_repr β h _ m)).mpr (by simp)))
      using 1
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, map_mul]
    ring
  · refine (count_le_succ_height_mul_pi β' h' _ (((block_diagonal_adjoint n).1 _).mp (g1 n hn β h) β') _ (by split_ifs <;> simp)).mp ?_
    simpa [apply_ite (algebraMap Ω F)] using g2 n hn β h β' h'

end w_arith.ValuedFieldExtensions_5.Loc
