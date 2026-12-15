module

public import P.ValuationSupportOfAdmissibleIndex_M21004
public import P.DistLeOfApproximatesLinear_M16380

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def lattice_height_data (V : Val) (φ : @padic_presentation_condition V) (u : @ConjugateIntegralOrder V → BoundedLatticePairs l) : DifferentialHeightData := ∏ p, @padic_presentation_condition.ev V φ fun r => u r p

def satisfies_evaluation_scheme (𝓜 : FiniteEvaluationScheme l) (V : Val) : Prop := ∀ φ : @padic_presentation_condition V, 𝓜.EtaleSolution (@ConjugateIntegralOrder V) (lattice_height_data V φ)

lemma etale_solution_shift {𝓜 : FiniteEvaluationScheme l} {f : (Λ → BoundedLatticePairs l) → DifferentialHeightData} (h : 𝓜.EtaleSolution Λ f) (r : Λ → Option Λ')
    (t : Λ → modular_matrix_space l) :
    𝓜.EtaleSolution Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma vanishing_bound_of_trdeg (𝓜 : FiniteEvaluationScheme l) (k : 𝓜.PrimitiveIdempotentData) : 𝓜.EtaleSolution (𝓜.ConjugateIntegralOrder k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma auxiliary_polynomial_of_representation (V : Val) (φ : @padic_presentation_condition V) : @auxiliary_coefficient_polynomial V _ l (2 ^ l) (lattice_height_data V φ) := by
  letI := V
  refine ⟨Empty, modular_matrix_space l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [lattice_height_data]

lemma satisfies_evaluation_scheme.exists_rescaled_parameter_bounds {𝓜 : FiniteEvaluationScheme l} {V : Val} (h : satisfies_evaluation_scheme 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.EtaleSolution Λ fun a => algebraic_independent_of_adjoin_eq_top (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert etale_solution_shift (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [lattice_height_data, padic_presentation_condition.ev, Sum.elim_inl, ← prod_indicator_eq_indicator_forall]
  congr 1
  funext p
  split_ifs <;> simp_all

def evaluation_height_condition_2 (𝓜 : FiniteEvaluationScheme l) (D local_congruence_of_intertwining i : ℕ) (Λ : Type) (f : (Λ → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  (f = 1 ∨ 𝓜.EtaleSolution Λ f) ∧ (∀ a, LieSupportProjector 0 i (f a)) ∧ ∀ a, isi_100 D (f a) ≤ 2 ^ local_congruence_of_intertwining

section
variable {𝓜 : FiniteEvaluationScheme l} {D local_congruence_of_intertwining i : ℕ} {V : Val}
lemma evaluation_height_condition_2.exists_polynomial_lift_with_support {f : (Λ → BoundedLatticePairs l) → DifferentialHeightData} (h : evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ f) (r : Λ → Option Λ') :
    evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using etale_solution_shift h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma evaluation_height_condition_2.adjoint_compatibility_of_pos_def {f : (Λ → BoundedLatticePairs l) → DifferentialHeightData} (h : f = 1 ∨ 𝓜.EtaleSolution Λ f) (hs : ∀ a, is_admissible_scalar (f a)) :
    evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ f :=
  ⟨h, fun a => (hs a).f670928, fun a => (hs a).exists_uniform_weight_power_bound.trans (one_le_pow₀ one_le_two)⟩
lemma evaluation_height_condition_2.tendsto_of_flat_valuation_transfer : evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ 1 := .adjoint_compatibility_of_pos_def (.inl rfl) fun _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer
lemma evaluation_height_condition_2.eq (h : satisfies_evaluation_scheme 𝓜 V) (j k : Λ) : evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ fun a => algebraic_independent_of_adjoin_eq_top (a j = a k) :=
  .adjoint_compatibility_of_pos_def (.inr (by simpa [← funext_iff] using h.exists_rescaled_parameter_bounds (· = ·) (some j) (some k))) fun _ => .algebraic_independent_of_adjoin_eq_top _
lemma evaluation_height_condition_2.algebraic_relation_of_cofinite_specializations (h : satisfies_evaluation_scheme 𝓜 V) (c : DifferentialHeightData) (hc : c = 0 ∨ c = 1) : evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .adjoint_compatibility_of_pos_def (.inr (by simpa using h.exists_rescaled_parameter_bounds (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact evaluation_height_condition_2.tendsto_of_flat_valuation_transfer
lemma evaluation_height_condition_2.mono {i'} {f : (Λ → BoundedLatticePairs l) → DifferentialHeightData} (e : i ≤ i') (h : evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ f) :
    evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma evaluation_height_condition_2.factorial_mem_prime_of_log_norm_bound (h : satisfies_evaluation_scheme 𝓜 V) (hV : V.AffineRelationSystem D 0 i) (hm : 2 * 2 ^ l ≤ local_congruence_of_intertwining) (φ : @padic_presentation_condition V)
    (r : @ConjugateIntegralOrder V → Λ) (t : @ConjugateIntegralOrder V → modular_matrix_space l) :
    evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining i Λ fun a => lattice_height_data V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using etale_solution_shift (h φ) (some ∘ r) t),
    fun a => joint_weight_filtration.f670928 (auxiliary_polynomial_of_representation V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (joint_weight_filtration.exists_uniform_weight_power_bound (auxiliary_polynomial_of_representation V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_bounded_lattice_pairs_le : card (BoundedLatticePairs l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev finite_evaluation_model {𝓜 : FiniteEvaluationScheme l} {V : Val} (h : satisfies_evaluation_scheme 𝓜 V) (D local_congruence_of_intertwining : ℕ) : GradedEtaleSubstitutionSystem where
  W := BoundedLatticePairs l
  EtaleSolution := evaluation_height_condition_2 𝓜 D local_congruence_of_intertwining
  exists_polynomial_lift_with_support := evaluation_height_condition_2.exists_polynomial_lift_with_support
  eq := evaluation_height_condition_2.eq h
  algebraic_relation_of_cofinite_specializations := evaluation_height_condition_2.algebraic_relation_of_cofinite_specializations h
  mono := evaluation_height_condition_2.mono
  D := D
  local_congruence_of_intertwining := local_congruence_of_intertwining
  lw := 2 ^ l
  f670928 h := h.2.1
  isi_100 h := h.2.2
  card := card_bounded_lattice_pairs_le

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev finite_family_space (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × finite_support_data × H
def fib_100 (H G : Type) [Fintype H] (β ld : ℕ) : finite_family_space H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (binary_row_index k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (support_complexity_bound (card H) β ld k.2.1)
instance : ∀ k, Fintype (fib_100 H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def combine_height_families (A : finite_family_type (BoundedLatticePairs l)) (B : H → finite_family_index_3 (BoundedLatticePairs l) H G β ld) : ∀ k, (fib_100 H G β ld k → BoundedLatticePairs l) → DifferentialHeightData
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_fiber_index_le (k : finite_family_space H) :
    card (fib_100 H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, binary_row_index a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (binary_row_index k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : support_complexity_bound (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [support_complexity_bound]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (support_complexity_bound (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def exi_136 (V : Val) {J : Type} [Fintype J] (A : J → finite_family_type (BoundedLatticePairs l)) (B : J → H → finite_family_index_3 (BoundedLatticePairs l) H G β ld) :
    FiniteEvaluationScheme l where
  PrimitiveIdempotentData := @padic_presentation_condition V ⊕ J × finite_family_space H
  ConjugateIntegralOrder := Sum.elim (fun _ => @ConjugateIntegralOrder V) fun k => fib_100 H G β ld k.2
  ite_101 := fun
    | .inl _ => inferInstanceAs (Fintype (@ConjugateIntegralOrder V))
    | .inr k => inferInstanceAs (Fintype (fib_100 H G β ld k.2))
  base := fun | .inl φ => lattice_height_data V φ | .inr k => combine_height_families (A k.1) (B k.1) k.2
end

theorem exists_bounded_sign_labeling {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {integral_family_condition_2 V : Val} {D i₀ s m : ℕ} {p : MonomialParameters} (hD : 0 < D) (hle : integral_family_condition_2.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @valuation_support_condition V D j p l s ∧ @permutation_bound_condition V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : FiniteEvaluationScheme l) (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2), card 𝓜.PrimitiveIdempotentData ≤ card (@padic_presentation_condition integral_family_condition_2) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.ConjugateIntegralOrder k) ≤ integral_family_condition_2.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @auxiliary_coefficient_polynomial V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        commutator_eq_pairing_smul (finite_evaluation_model h D' (2 * s)) p j ∧ finite_permutation_bound (finite_evaluation_model h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 submodule_independence using hR
  let 𝓜 := exi_136 integral_family_condition_2 A B
  have h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2 := fun φ => vanishing_bound_of_trdeg 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : finite_family_space H),
      (∀ a, LieSupportProjector (i₀ + j) (i₀ + j + 1) (combine_height_families (A j) (B j) k a) ∧
        isi_100 D (combine_height_families (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      evaluation_height_condition_2 𝓜 D' (2 * s) (i₀ + j + 1) _ (combine_height_families (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (vanishing_bound_of_trdeg 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (integral_test_bound_mono hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@padic_presentation_condition integral_family_condition_2 ⊕ Fin m × finite_family_space H) ≤ _
    simp [finite_support_data, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin integral_family_condition_2.a) ≤ _
      simp
      omega
    · exact (card_fiber_index_le k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (joint_weight_filtration.lift' hle (auxiliary_polynomial_of_representation integral_family_condition_2 φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (submodule_independence j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, h_loc_9372, h_loc_2490⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (h_loc_9372 x).dist_le_of_approximates_linear hD hD', h_loc_2490⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).dist_le_of_approximates_linear hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (submodule_independence j q st v).2⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
