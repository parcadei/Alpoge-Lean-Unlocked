import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.Z.PolynomialEvaluation_5
open MvPolynomial PolynomialMethods.K AckermannBounds_1
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : MonomialPhaseOperator S N) : MonomialPhaseOperator κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def polynomial_locus_presentation (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev ChainMatrixConditions (κ τ : Type) (N : ℕ) := (MonomialPhaseOperator κ N → ℂ) × (MonomialPhaseOperator κ N → ℂ) × (τ → Fin N → MonomialPhaseOperator κ N → ℂ)
theorem bounded_chain_coordinate (o : ContainsSpecialLinear_1 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : bounded_automorphy_condition N V) {g : MvPolynomial κ ℂ}
    (hg : ZeroFreePolydisc N g) (S : Set κ) (t : τ) : bounded_automorphy_condition (A 1 N) fun p : Unit × ChainMatrixConditions κ τ N =>
      polynomial_locus_presentation V g (valuation_bound_polynomial_eval p.2.1) (valuation_bound_polynomial_eval p.2.2.1) S fun i => valuation_bound_polynomial_eval (p.2.2.2 t i ∘ ext S) := by
  have : ScaleDominates (det_102 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : ScaleDominates (det_102 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 o) hV).comp
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 o) hg
  unfold polynomial_locus_presentation
  exact bounded_relation_estimate o
theorem exists_nonvanishing_eval (o : ContainsSpecialLinear_1 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : bounded_automorphy_condition N V) :
    (bounded_automorphy_condition (A 1 N) fun p : Unit × ChainMatrixConditions κ τ N => ∃ y, V y ∧ ¬ eval y (valuation_bound_polynomial_eval p.2.1) * eval y (valuation_bound_polynomial_eval p.2.2.1) = 0) ∧ smooth_transition_chain_rule ℂ (ChainMatrixConditions κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : ScaleDominates (det_102 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : ScaleDominates (det_102 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 o) hV).comp
  exact ⟨bounded_relation_estimate o, bound_of_contains_special_linear o _, bound_of_contains_special_linear o _⟩
theorem exists_quartic_duplication_matrix (o : ContainsSpecialLinear_1 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : bounded_automorphy_condition N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, ZeroFreePolydisc N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, polynomial_locus_presentation V (g t) a b (S t) (e t)) :
    ∃ a b, ZeroFreePolydisc (A 4 N) a ∧ ZeroFreePolydisc (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, ZeroFreePolydisc (A 4 N) (e i)) ∧ polynomial_locus_presentation V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := exists_nonvanishing_eval o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, smooth_transition_chain_rule ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, deformed_anticommutator⟩, r⟩, -⟩ := box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit (ChainMatrixConditions κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (valuation_bound_polynomial_eval p.2.1) * eval y (valuation_bound_polynomial_eval p.2.2.1) = 0) ∧ ∀ t, polynomial_locus_presentation V (g t) (valuation_bound_polynomial_eval p.2.1) (valuation_bound_polynomial_eval p.2.2.1) (S t) fun i => valuation_bound_polynomial_eval (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => bounded_chain_coordinate o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (local_congruence_of_intertwining μ), fun μ => b.coeff (local_congruence_of_intertwining μ), fun t i μ => (e t i).coeff (local_congruence_of_intertwining fun j => μ j.1)) (by
      have : ∀ t i, valuation_bound_polynomial_eval ((fun μ : MonomialPhaseOperator κ N => (e t i).coeff (local_congruence_of_intertwining fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg valuation_bound_polynomial_eval (funext fun μ => congrArg (fun ν => (e t i).coeff (local_congruence_of_intertwining ν)) (funext fun j => dif_pos j.2))).trans (reconstruct_from_coefficients (he t i))
      simp only [reconstruct_from_coefficients ha, reconstruct_from_coefficients hb, this]
      exact ⟨n, h⟩)
  have s : dependent_automorphy_entries ℂ (A 4 N) x := box_parametrization_principle.weighted_vanishing_transfer.1 Unit (ChainMatrixConditions κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, zero_free_polydisc_of_coeff_bounds (fun μ => s (.inl (μ, ()))) k, zero_free_polydisc_of_coeff_bounds (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => zero_free_polydisc_of_coeff_bounds (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), deformed_anticommutator t⟩⟩

end PolynomialMethods.Z.PolynomialEvaluation_5
