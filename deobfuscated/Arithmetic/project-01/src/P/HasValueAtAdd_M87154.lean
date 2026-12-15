import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (FilteredValuationUnit)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace block_frame_and_weight_action_laws
variable {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n)

theorem row_empty (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [BlockMatrixModel.row, K.mon_empty]

theorem empty_minor_delta {σ : Type} [DecidableEq σ] [exponent_vector_bound σ] (α γ : σ) :
    K.exists_complementary_rank_minor σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [BlockMatrixModel.exists_complementary_rank_minor]
  split_ifs <;> simp [row_empty]

theorem minor_row_apply {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] (α : σ) (v : σ × K.C → ℤ) :
    gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α v = ∑ I, K.row (exponent_vector_bound.int α) I * (v (α, I) : A.Pol_101) := by
  simp only [gram_form_eq_quadratic_of_sum, BlockMatrixModel.exists_complementary_rank_minor, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem gram_form_empty {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] {α : σ}
    (h : exponent_vector_bound.int α = true) (v : σ × K.C → ℤ) : gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α v = v (α, ∅) := by
  simp [minor_row_apply, BlockMatrixModel.row, h]

theorem weighted_incidence_apply {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    gram_form_eq_quadratic_of_sum (weighted_incidence_operator top bot e w) α v = gram_form_eq_quadratic_of_sum w α v + ∑ β with top β = α, e β * gram_form_eq_quadratic_of_sum w (bot β) v := by
  simp only [gram_form_eq_quadratic_of_sum, weighted_incidence_operator, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem incidence_apply_of_not_top {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : weighted_incidence_operator_1 top bot c v l = v l := by
  simp [weighted_incidence_operator_1, h]

theorem weighted_incidence_comp {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    weighted_incidence_operator_1 top bot c' (weighted_incidence_operator_1 top bot c v) = weighted_incidence_operator_1 top bot (c + c') v := by
  funext l
  simp only [weighted_incidence_operator_1, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem weighted_incidence_zero {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : weighted_incidence_operator_1 top bot 0 v = v := by
  funext l
  simp [weighted_incidence_operator_1]

theorem weighted_incidence_row_condition {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : matrix_row_condition (weighted_incidence_operator_1 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨weighted_incidence_operator_1 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [weighted_incidence_operator_1, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [weighted_incidence_comp h, neg_add_cancel, weighted_incidence_zero]

theorem top_ne_bot_of_int_flag {σ B : Type} [exponent_vector_bound σ] {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ] {B : Type} [Fintype B]

theorem gram_incidence_update {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α (weighted_incidence_operator_1 top bot c v) =
      gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.Pol_101) := by
  rw [minor_row_apply, minor_row_apply]
  simp only [weighted_incidence_operator_1, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [BlockMatrixModel.val, Finset.sum_mul, BlockMatrixModel.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem weighted_incidence_complementary_minor {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.Pol_101) : weight_map_compatible (weighted_incidence_operator_1 top bot c) (weighted_incidence_operator top bot e (K.exists_complementary_rank_minor σ))
      (weighted_incidence_operator top bot (fun β => e β + K.val (c β)) (K.exists_complementary_rank_minor σ)) := by
  refine ⟨weighted_incidence_row_condition (top_ne_bot_of_int_flag hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) (bot β) u = u (bot β, ∅) :=
    fun β u => gram_form_empty K (hk β).2 u
  have hs : ∀ β, weighted_incidence_operator_1 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    incidence_apply_of_not_top top bot c v fun β' => top_ne_bot_of_int_flag hk β' β
  rw [weighted_incidence_apply, weighted_incidence_apply, gram_incidence_update K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [exponent_vector_bound σ] in
theorem projective_direction_of_constant_coeff_indep {𝒜 : Type} (P : A.IntegralFieldRealization) (w : σ → 𝒜 → A.Pol_101)
    (h : ∀ g : σ → Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    projective_direction_relation P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem weighted_incidence_preserves_condition {σ : Type} [Finite σ] [DecidableEq σ] [exponent_vector_bound σ] {top bot : B → σ}
    (hk : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true) (e : B → A.Pol_101) (P : A.IntegralFieldRealization) :
    projective_direction_relation P (weighted_incidence_operator top bot e (K.exists_complementary_rank_minor σ)) := by
  have hbot : ∀ (β : B) (γ : σ), exponent_vector_bound.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), exponent_vector_bound.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine projective_direction_of_constant_coeff_indep P _ fun g hg => ?_
  have h1 : ∀ γ, exponent_vector_bound.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [weighted_incidence_operator, empty_minor_delta, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : exponent_vector_bound.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [weighted_incidence_operator, empty_minor_delta, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : exponent_vector_bound.int α
    · simp [h1 α hα']
    · simp [weighted_incidence_operator, empty_minor_delta, Ne.symm hα, htop _ α hα']
  · simp

theorem block_frame_compatibility : BlockFrameCompatibility K σ where
  frame P := by
    refine projective_direction_of_constant_coeff_indep P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [empty_minor_delta, Ne.symm hα]) (by simp)] at this
    simpa [empty_minor_delta] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change gram_form_eq_quadratic_of_sum (K.exists_complementary_rank_minor σ) (f β) v = _
    rw [minor_row_apply, minor_row_apply, hk]
    rfl
  add α γ u eva_108 hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨theta_addition_condition_of_plane_curve (transfer_exponent α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [theta_addition_condition_of_plane_curve, transfer_exponent, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [theta_addition_condition_of_plane_curve, transfer_exponent, Function.update_apply, eva_108.symm]
      · simp [theta_addition_condition_of_plane_curve, transfer_exponent, Function.update_apply, h1]
    · simp only [weighted_incidence_apply, minor_row_apply]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, theta_addition_condition_of_plane_curve, transfer_exponent,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [theta_addition_condition_of_plane_curve, transfer_exponent, hβ, Ne.symm hβ]
  finite_polynomial_system_estimate top bot c hsep := by
    refine ⟨fun v => ?_, weighted_incidence_row_condition (fun β β' => hsep.2 β β') c, fun hk e => weighted_incidence_complementary_minor K hk c e⟩
    rw [weighted_incidence_comp (fun β β' => hsep.2 β β'), add_neg_cancel, weighted_incidence_zero]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem weight_matrix_minor_bound (z : ι → K.C → ℤ) : normalized_weight_polynomial K dep z = weighted_incidence_operator (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep))
    (fun β => (β, true)) (fun β => K.val (z (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [normalized_weight_polynomial, w_arith.G.exists_fraction_of_adjoin_eq, weighted_incidence_operator]

theorem has_value_at_add (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [BlockMatrixModel.val, add_mul, Finset.sum_add_distrib]

end block_frame_and_weight_action_laws

open block_frame_and_weight_action_laws in
theorem core_hypothesis_holds_6 : prime_splitting_hypothesis := by
  intro A n K
  refine ⟨fun σ _ _ _ => block_frame_compatibility K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : FilteredNilpotentGenerators dep, exponent_vector_bound.int (((β, false) : NormalizedWeightCoordinates dep)) = false ∧
      exponent_vector_bound.int (((β, true) : NormalizedWeightCoordinates dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_ne_bot_of_int_flag hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, weight_matrix_minor_bound K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [normalized_weight_polynomial, w_arith.G.exists_fraction_of_adjoin_eq, BlockMatrixModel.val]
  · funext v l
    simp [weight_coordinate_operator, weighted_incidence_operator_1]
  · simp only [weight_coordinate_operator]
    rw [weighted_incidence_comp hsep]
    have h0 : ((fun β : FilteredNilpotentGenerators dep => z (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) + fun β => (-z) (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = 0 := by
      funext β I
      simp
    rw [h0, weighted_incidence_zero]
  · have he : (fun β : FilteredNilpotentGenerators dep => K.val ((z' + z) (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))) =
        fun β => K.val (z' (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) + K.val (z (w_arith.G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) := by
      funext β
      rw [Pi.add_apply, has_value_at_add]
    rw [weight_matrix_minor_bound, weight_matrix_minor_bound, he]
    exact weighted_incidence_complementary_minor K hk _ _
  · rw [weight_matrix_minor_bound]
    exact weighted_incidence_preserves_condition K hk _ P

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
