import P.RationalAdjointSpan_M74189
noncomputable section
namespace w_arith.EffectiveForm_1
open scoped Classical

namespace NatSum
variable {P : Type} [Pol_100 P]

def reindex_hom {P' : Type} [Pol_100 P'] (V : P → Type) (ρ : P' → P) (h : SublatticeShiftAndTailConditions ρ) :
    Hom ((AnalyticLocalSection.exists_valuation_adapted_coordinates P').exists_exponential_counting_parameters fun π => V (ρ π)) ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def reindex_local_section {Γ' : AnalyticLocalSection} {V I : P → Type} (ρ : Hom Γ' ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((AnalyticLocalSection.exists_valuation_adapted_coordinates (Σ π, I π)).exists_exponential_counting_parameters fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.inertia_action_of_finite_order.bounded_sum_sigma_lift j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : supported_on (V π)), τ.k} (h : NaturalScalarFamilyCondition V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    NaturalScalarFamilyCondition V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem parametric_polynomial_data_comp {P' : Type} [Pol_100 P'] {V : P → Type} {φ : ∀ π (τ : supported_on (V π)), τ.k} {ρ : P' → P} (h : NaturalScalarFamilyCondition V φ)
    (t : SublatticeShiftAndTailConditions ρ) : NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.homogeneous_term_weight.pull (reindex_hom V ρ t)⟩

theorem weighted_order_ideal_sum {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem bounded_sum_absolute_value_dite (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : SublatticeShiftAndTailConditions c₁) (t₂ : SublatticeShiftAndTailConditions c₂) :
    SublatticeShiftAndTailConditions fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : supported_on (V π)), τ.k} (p : P → Prop)
    (h₁ : NaturalScalarFamilyCondition (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : NaturalScalarFamilyCondition (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : NaturalScalarFamilyCondition V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.homogeneous_term_weight
  obtain ⟨c₂, t₂, d₂⟩ := h₂.homogeneous_term_weight
  refine ⟨_, bounded_sum_absolute_value_dite p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem parametric_polynomial_data_eval (hd : PredicateClosureAxioms) {V : P → Type} (a : ∀ π, V π) :
    scalar_family_condition ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V) fun π x => x.2 (a π) :=
  (hd.var (Γ := AnalyticLocalSection.exists_valuation_adapted_coordinates P) V).pullback_of_parameter_condition (Hom.exists_root_reflection_matrix _) a

end NatSum

open NatSum in
theorem intermediate_abs_bound_holds : intermediate_abs_bound := by
  intro hd ht
  refine
    { pull := fun h t => parametric_polynomial_data_comp h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, parametric_polynomial_data_eval hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.homogeneous_term_weight hg.homogeneous_term_weight⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.homogeneous_term_weight hg.homogeneous_term_weight⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.homogeneous_term_weight hg.homogeneous_term_weight⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.homogeneous_term_weight hg.homogeneous_term_weight⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.homogeneous_term_weight hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI blo_104
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (SublatticeShiftAndTailConditions.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (blo_104 _ Subtype.val (SublatticeShiftAndTailConditions.val .id') fun π => Classical.choose (weighted_order_ideal_sum _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (weighted_order_ideal_sum _ π.2))
  · intro P _ V I S f g hS hf hg
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · have hs : S π τ' = σ ∘ S π τ := funext fun i => hS.2.map ⟨π, i⟩ τ τ' σ e
      by_cases h0 : S π τ = 0
      · have h1 : S π τ' = 0 := by
          rw [hs, h0]
          funext i
          simp
        rw [if_pos h1, if_pos h0]
        exact hf.map π τ τ' σ e
      · have h1 : ¬S π τ' = 0 := fun h => h0 (funext fun i => by simpa [hs] using congrFun h i)
        rw [if_neg h1, if_neg h0]
        exact hg.map π τ τ' σ e
    · refine ht.ite ?_ hf.homogeneous_term_weight hg.homogeneous_term_weight
      exact matrix_abs_value.congr (e := fun π x => funext_iff)
        (hd.hom_bound hS.1 fun Γ' ρ j => ht.eq (hS.2.homogeneous_term_weight.pull (reindex_local_section ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.homogeneous_term_weight.pull (reindex_local_section ρ j)
      exact hS.1.2.hei_100 fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (parameterized_family_condition.intro fun Γ' ρ j => A.homogeneous_term_weight.pull (reindex_local_section ρ j))

end w_arith.EffectiveForm_1
