import P.SupChartEqAndAdMem_M73231
noncomputable section
namespace w_arith.EffectiveForm_1
open scoped Classical

namespace FiniteSumEstimates
variable {P : Type} [Pol_100 P]

theorem bounded_sum_of_size_le {α β : Type} [Pol_100 α] [Pol_100 β] {f : α → β} (h : ∀ a, sz (f a) ≤ sz a) : SublatticeShiftAndTailConditions f :=
  SublatticeShiftAndTailConditions.id'.bounded_sum_of_size_le_1 h

theorem subgroup_growth_condition_psigma (p : P → Prop) {A : {π // p π} → Type} (h : subgroup_growth_condition A) : subgroup_growth_condition fun π => Σ' h : p π, A ⟨π, h⟩ := by
  have := h.1
  obtain ⟨B, c, m, b⟩ := h.2
  refine ⟨fun π => inferInstance, ⟨B, c, m, fun π => ?_⟩⟩
  show Nat.card _ ≤ B (sz π)
  by_cases hp : p π
  · have e : Nat.card (Σ' h : p π, A ⟨π, h⟩) = Nat.card (A ⟨π, hp⟩) :=
      Nat.card_congr ⟨fun x => x.2, fun k => ⟨hp, k⟩, fun _ => rfl, fun _ => rfl⟩
    rw [e]
    exact b ⟨π, hp⟩
  · have : IsEmpty (Σ' h : p π, A ⟨π, h⟩) := ⟨fun x => hp x.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem subgroup_growth_forall {I : P → Type} {K : (Σ π, I π) → Type} (hI : subgroup_growth_condition I) (hK : subgroup_growth_condition K) :
    subgroup_growth_condition fun π => ∀ i, K ⟨π, i⟩ := by
  have := hI.1
  have := hK.1
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := hK.2.exists_uniform_eventual_bound
  refine ⟨fun π => inferInstance, (scaled_matrix_product_expansion.pow hI.2).hei_100 fun π => ?_⟩
  have := Fintype.ofFinite (I π)
  rw [Nat.card_pi]
  calc ∏ i, Nat.card (K ⟨π, i⟩) ≤ ∏ _i : I π, c π := Finset.prod_le_prod' fun i _ => hc π i
    _ = c π ^ Nat.card (I π) := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

def FiniteScaleParameters (V : P → Type) (f : ∀ π, supported_on (V π) → ℝ) : Prop :=
  ∃ (K : P → Type) (S : ∀ π (τ : supported_on (V π)), K π → τ.k), supported_family_condition V K S ∧ ∀ π τ, f π τ = ⨆ k, τ.v (S π τ k)

variable {V : P → Type}

theorem FiniteScaleParameters.congr {f g : ∀ π, supported_on (V π) → ℝ} (h : FiniteScaleParameters V f) (e : ∀ π τ, g π τ = f π τ) : FiniteScaleParameters V g :=
  let ⟨K, S, hS, e'⟩ := h; ⟨K, S, hS, fun π τ => (e π τ).trans (e' π τ)⟩

theorem FiniteScaleParameters.nonneg_of_invariant_approximation {f : ∀ π, supported_on (V π) → ℝ} (h : FiniteScaleParameters V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨K, S, hS, e⟩ := h
  rw [e]
  exact Real.iSup_nonneg fun k => τ.v.nonneg _

theorem FiniteScaleParameters.pull (ha : PolynomialPullbackAxioms) {P' : Type} [Pol_100 P'] {ρ : P' → P} {f : ∀ π, supported_on (V π) → ℝ} (h : FiniteScaleParameters V f)
    (t : SublatticeShiftAndTailConditions ρ) : FiniteScaleParameters (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => K (ρ π), fun π => S (ρ π), ⟨hS.1.comp t, ?_⟩, fun π => e (ρ π)⟩
  exact ha.pull hS.2 (ρ := fun q : (Σ π, K (ρ π)) => (⟨ρ q.1, q.2⟩ : Σ π, K π))
    ((t.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id')).bounded_sum_of_size_le_1 fun _ => le_rfl)

theorem FiniteScaleParameters.hypersurface_bound_of_jacobian (ha : PolynomialPullbackAxioms) {f : ∀ π (τ : supported_on (V π)), τ.k} (h : NaturalScalarFamilyCondition V f) : FiniteScaleParameters V fun π τ => τ.v (f π τ) :=
  ⟨fun _ => Unit, fun π τ (_ : Unit) => f π τ, ⟨subgroup_growth_condition.const Unit, ha.pull h (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id')⟩, fun _ _ => ciSup_const.symm⟩

theorem FiniteScaleParameters.mul (ha : PolynomialPullbackAxioms) {f g : ∀ π, supported_on (V π) → ℝ} (hf : FiniteScaleParameters V f) (hg : FiniteScaleParameters V g) :
    FiniteScaleParameters V fun π τ => f π τ * g π τ := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π × L π, fun π τ q => S π τ q.1 * T π τ q.2, ⟨hS.1.witt_filtration_finset_prod hT.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.mul (ha.pull hS.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.1⟩ : Σ π, K π)) (bounded_sum_of_size_le fun _ => le_rfl))
      (ha.pull hT.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.2⟩ : Σ π, L π)) (bounded_sum_of_size_le fun _ => le_rfl))
  · have := hS.1.1 π
    have := hT.1.1 π
    dsimp only
    rw [e, e', ← sup_product_valuation_mul _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    simp only [map_mul]

theorem FiniteScaleParameters.max (ha : PolynomialPullbackAxioms) {f g : ∀ π, supported_on (V π) → ℝ} (hf : FiniteScaleParameters V f) (hg : FiniteScaleParameters V g) :
    FiniteScaleParameters V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π ⊕ L π, fun π τ => Sum.elim (S π τ) (T π τ), ⟨hS.1.pol_100 hT.1, ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, K π ⊕ L π) => V q.1) (I := fun q => K q.1) (J := fun q => L q.1)
      (f := fun q τ x => Sum.elim (S q.1 τ) (T q.1 τ) x) (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, K π)) (t.bounded_sum_of_size_le_1 fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hT.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, L π)) (t.bounded_sum_of_size_le_1 fun _ => le_rfl)
  · have := hS.1.1 π
    have := hT.1.1 π
    have h : ∀ x, τ.v (Sum.elim (S π τ) (T π τ) x) =
        Sum.elim (fun k => τ.v (S π τ k)) (fun l => τ.v (T π τ l)) x := fun x => by cases x <;> rfl
    dsimp only
    rw [iSup_congr h, i_sup_sum_elim_eq_max _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _, e, e']

theorem FiniteScaleParameters.ana_100 (ha : PolynomialPullbackAxioms) {I : P → Type} {F : ∀ π, supported_on (V π) → I π → ℝ} (hI : subgroup_growth_condition I)
    (h : FiniteScaleParameters (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : FiniteScaleParameters V fun π τ => ⨆ i, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => Σ i, K ⟨π, i⟩, fun π τ q => S ⟨π, q.1⟩ τ q.2,
    ⟨hI.finsum_sigma_of_finite_support (I := fun a j => K ⟨a, j⟩) hS.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.pull hS.2 (ρ := fun q : (Σ π, Σ i, K ⟨π, i⟩) => (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ p, K p))
      (bounded_sum_of_size_le fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    rw [isup_sigma_nonneg (fun i k => τ.v (S ⟨π, i⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact iSup_congr fun i => e ⟨π, i⟩ τ

theorem FiniteScaleParameters.witt_filtration_finset_prod (ha : PolynomialPullbackAxioms) {I : P → Type} {F : ∀ π, supported_on (V π) → I π → ℝ} (hI : subgroup_growth_condition I)
    (h : FiniteScaleParameters (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    FiniteScaleParameters V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  have hI' : subgroup_growth_condition fun π => {i // i ∈ s π} := hI.subgroup_growth_condition_subtype fun π i => i ∈ s π
  have hK' : subgroup_growth_condition fun p : (Σ π, {i // i ∈ s π}) => K ⟨p.1, p.2.1⟩ :=
    hS.1.comp ((SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id').bounded_sum_sigma_lift fun p => p.2.1)
  refine ⟨fun π => ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩, fun π τ g => ∏ i, S ⟨π, i.1⟩ τ (g i),
    ⟨subgroup_growth_forall (K := fun p => K ⟨p.1, p.2.1⟩) hI' hK', ?_⟩, fun π τ => ?_⟩
  · refine ha.prod (V := fun q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩) => V q.1)
      (I := fun q => {i // i ∈ s q.1}) (S := fun q τ i => S ⟨q.1, i.1⟩ τ (q.2 i)) ⟨hI'.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id'), ?_⟩
    exact ha.pull hS.2 (ρ := fun r : (Σ q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩), {i // i ∈ s q.1}) =>
      (⟨⟨r.1.1, r.2.1⟩, r.1.2 r.2⟩ : Σ p, K p)) (bounded_sum_of_size_le fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    simp only [map_prod]
    rw [isup_prod_eq_prod_isup (fun (i : {i // i ∈ s π}) k => τ.v (S ⟨π, i.1⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact (Finset.prod_coe_sort (s π) (fun i => F π τ i)).symm.trans
      (Finset.prod_congr rfl fun i _ => e ⟨π, i.1⟩ τ)

theorem FiniteScaleParameters.cases (ha : PolynomialPullbackAxioms) {f : ∀ π, supported_on (V π) → ℝ} (p : P → Prop)
    (h₁ : FiniteScaleParameters (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : FiniteScaleParameters (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : FiniteScaleParameters V f := by
  obtain ⟨K₁, S₁, hS₁, e₁⟩ := h₁
  obtain ⟨K₂, S₂, hS₂, e₂⟩ := h₂
  refine ⟨fun π => (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩),
    fun π τ => Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2),
    ⟨(subgroup_growth_condition_psigma p hS₁.1).pol_100 (subgroup_growth_condition_psigma (fun π => ¬p π) hS₂.1), ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩)) => V q.1)
      (I := fun q => Σ' h : p q.1, K₁ ⟨q.1, h⟩) (J := fun q => Σ' h : ¬p q.1, K₂ ⟨q.1, h⟩)
      (f := fun q τ x => Sum.elim (fun x => S₁ ⟨q.1, x.1⟩ τ x.2) (fun x => S₂ ⟨q.1, x.1⟩ τ x.2) x)
      (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS₁.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₁ q)) (t.bounded_sum_of_size_le_1 fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hS₂.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₂ q)) (t.bounded_sum_of_size_le_1 fun _ => le_rfl)
  · have := fun h => hS₁.1.1 ⟨π, h⟩
    have := fun h => hS₂.1.1 ⟨π, h⟩
    have hx : ∀ x, τ.v (Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2) x) =
        Sum.elim (fun x : (Σ' h : p π, K₁ ⟨π, h⟩) => τ.v (S₁ ⟨π, x.1⟩ τ x.2))
          (fun x : (Σ' h : ¬p π, K₂ ⟨π, h⟩) => τ.v (S₂ ⟨π, x.1⟩ τ x.2)) x := fun x => by cases x <;> rfl
    rw [iSup_congr hx, i_sup_sum_elim_eq_max _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    by_cases hp : p π
    · rw [i_sup_psigma_of_true (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        i_sup_psigma_of_false (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun h => h hp),
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₁ ⟨π, hp⟩ τ
    · rw [i_sup_psigma_of_false (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) hp,
        i_sup_psigma_of_true (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        max_eq_right (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₂ ⟨π, hp⟩ τ

end FiniteSumEstimates
end w_arith.EffectiveForm_1
