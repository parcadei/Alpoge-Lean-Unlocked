import P.EtaleSolutionProductRatio_M43977
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedSubmodules.W
open Set UniformBounds_1
open ValuedFieldExtensions_6 (sup_coordinate_valuation)
open Fintype (card)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
theorem zpow_mul_mem_padic_int_iff {α : Type} [Nonempty α] {S : Set α} {s : ℕ} (h : S.encard ≤ s) : ∃ f : Fin s → α, S ⊆ range f := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin s) (by
    rw [encard_eq_coe_toFinset_card, Nat.cast_le, toFinset_card] at h
    rwa [Fintype.card_fin])
  exact ⟨Function.extend g Subtype.val fun _ => Classical.arbitrary α, fun a m => ⟨g ⟨a, m⟩, g.injective.extend_apply _ _ _⟩⟩
theorem exists_fiber_sum_ge_div {κ : Type} [Fintype κ] {N : ℕ} (C : ℕ) (h : card κ ≤ N) (Q : Fin (2 ^ N * C + 1) → κ → Prop) : ∃ f : Fin (C + 1) ↪o Fin (2 ^ N * C + 1), ∀ i j, Q (f i) = Q (f j) := by
  classical
  obtain ⟨y, l⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card Q (n := C) (by
    rw [Fintype.card_fun, Fintype.card_prop, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right C (Nat.pow_le_pow_right two_pos h)))
  have m := fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt l) i)).2
  exact ⟨_, fun i j => (m i).trans (m j).symm⟩
variable {k K σ ι β : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype β] {O : ValuationSubring K} {π : K}
theorem specializes_of_normalized_monomials (un : siegel_uniformization_1 O π) {a w : K} (h : O.valuation a < O.valuation w) : O.valuation a ≤ O.valuation (π * w) := by
  have p := zero_le.trans_lt h
  have := un.2.2 (a / w) (by rw [map_div₀]; exact (div_lt_one₀ p).2 h)
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
def Moc_103 (D : σ → Derivation k K K) (x : ι → K) (c m : ℕ) (p : K) (U : β → K) (O : ValuationSubring K) (ρ : ℕ) : Prop :=
  ∃ π, siegel_uniformization_1 O π ∧ ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (p * π ^ ρ) * (ht x O ^ c * O.valuation (eval_complexity_bound D u) ^ m) ≤ sup_coordinate_valuation O U
theorem exists_rescaled_parameter_bounds {D : σ → Derivation k K K} {x : ι → K} {c m m' : ℕ} {p p' X : K} {U U' : β → K} {v : σ → K} (un : siegel_uniformization_1 O π) (distinguished_relation_term_1 : ∀ j, v j ∈ O)
    (homogeneous_relation_matrix : ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (eval_complexity_bound D u) ≤ O.valuation (eval_complexity_bound D v)) (e : ht x O = O.valuation X) (up : sup_coordinate_valuation O U ≤ O.valuation (p * (X ^ c * eval_complexity_bound D v ^ m))) (r : ℕ)
    (h : Moc_103 D x c m' p' U' O r) (tr : ∀ ρ < r, Moc_103 D x c m p U O ρ → Moc_103 D x c m' p' U' O ρ) :
    ∃ ρ, O.valuation (p' * π ^ ρ * (X ^ c * eval_complexity_bound D v ^ m')) ≤ sup_coordinate_valuation O U' ∧ sup_coordinate_valuation O U ≤ O.valuation (p * π ^ ρ * (X ^ c * eval_complexity_bound D v ^ m)) := by
  have lo : ∀ ρ, Moc_103 D x c m' p' U' O ρ → O.valuation (p' * π ^ ρ * (X ^ c * eval_complexity_bound D v ^ m')) ≤ sup_coordinate_valuation O U' := fun ρ ⟨π', u', q⟩ => by
    have := q v distinguished_relation_term_1
    simp only [map_mul, map_pow, e, le_antisymm (un.2.2 _ u'.2.1) (u'.2.2 _ un.2.1)] at this ⊢
    exact this
  induction r with
  | zero => exact ⟨0, lo 0 h, by rwa [pow_zero, mul_one]⟩
  | succ r ih =>
    by_cases q : Moc_103 D x c m p U O r
    · exact ih (tr r r.lt_succ_self q) fun ρ l => tr ρ (l.trans r.lt_succ_self)
    obtain ⟨u, quotient_valuation_subring, l⟩ : ∃ u : σ → K, (∀ j, u j ∈ O) ∧ sup_coordinate_valuation O U < O.valuation (p * π ^ r) * (ht x O ^ c * O.valuation (eval_complexity_bound D u) ^ m) := by
      by_contra! n
      exact q ⟨π, un, n⟩
    refine ⟨r + 1, lo _ h, Finset.sup_le fun a _ => (specializes_of_normalized_monomials un (w := p * π ^ r * (X ^ c * eval_complexity_bound D v ^ m)) ((valuation_le_sup_1 O U a).trans_lt (l.trans_le ?_))).trans_eq (congrArg _ (by ring))⟩
    rw [map_mul _ (p * π ^ r), map_mul _ (X ^ c), map_pow _ X, map_pow _ (eval_complexity_bound D v), e]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' (homogeneous_relation_matrix u quotient_valuation_subring) m))
end UniformPoints_1.ValuedSubmodules.W
