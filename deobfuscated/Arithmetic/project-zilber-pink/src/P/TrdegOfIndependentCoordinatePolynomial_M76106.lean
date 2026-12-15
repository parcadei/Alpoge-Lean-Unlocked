import P.LeExpandedBoundOfLevelLe_M87340
import P.ExistsMonicDivisionDegreeBound_M25418
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open PolynomialMethods.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def rational_matrix_bound_base (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem eval_weighted_degree_sum (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (rational_matrix_bound_base d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [rational_matrix_bound_base, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem homogenization_degree_successor (d : ℕ) (c : (κ → Fin N) → ℂ) : (rational_matrix_bound_base d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem exists_homogeneous_coefficient_array {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, rational_matrix_bound_base d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [rational_matrix_bound_base, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (homogenization_degree_successor d _).coeff_eq_zero e]
theorem polynomial_evaluation_valuation {s : Sc} {α : Type} [WeightedAutomorphyFactor ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : PadicComplexValuation ℂ s f i] [BoundedProjectionData ℂ s x j]
    [ScaleDominates s (Fintype.card κ) k] [ScaleDominates s N l] : PadicComplexValuation ℂ s (fun a => eval x (rational_matrix_bound_base d (f a))) (max (max i j) (max k l) + 5) := by
  have : ScaleDominates s (smooth_transition_chain_rule ℂ α) i := ⟨u.c⟩
  exact (inferInstance : PadicComplexValuation ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.symplectic_similitude_restriction fun a => eval_weighted_degree_sum _ _
attribute [local instance] polynomial_evaluation_valuation
theorem exists_definable_point {β : Type} [WeightedAutomorphyFactor ℂ β] (b : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ β ≤ R) {S : β → Prop} (h : bounded_automorphy_condition R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ dependent_automorphy_entries ℂ (A 3 R) x') ∧ ({x | S x}.Countable → dependent_automorphy_entries ℂ (A 3 R) x) := by
  have u : ∀ R, smooth_transition_chain_rule ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, ArithmeticProjectorData ℂ (A 2 R) () x → dependent_automorphy_entries ℂ (A 3 R) x := fun x a =>
    scale_add 1 2 R ▸ ValuedSubfields_1.weighted_vanishing_transfer.1 Unit β _ (le_trans b (le_expanded_bound_of_level_le 2 R)) (u _) (c.trans (le_expanded_bound_of_level_le 2 R)) () x (·.elim) a
  exact (estimate_le_of_index_le.polynomial_methods_valuation_extension_principle Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def grid_data_condition (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (rational_matrix_bound_base δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (rational_matrix_bound_base (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (rational_matrix_bound_base (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (rational_matrix_bound_base ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (rational_matrix_bound_base (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (rational_matrix_bound_base δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem grid_data_condition.trdeg_of_independent_coordinate_polynomials {p} (s : grid_data_condition δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : grid_data_condition δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (homogenization_degree_successor _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (homogenization_degree_successor (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((homogenization_degree_successor (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      rational_matrix_bound_base ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * rational_matrix_bound_base (δ + h) (p.2.1 t) ^ (i : ℕ) * rational_matrix_bound_base δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((homogenization_degree_successor _ _).mul ((homogenization_degree_successor _ _).pow _)).mul ((homogenization_degree_successor _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem grid_data_condition.exists_bounded_degree_coefficients {p} (s : grid_data_condition δ h l x p) (b : ContainsSpecialLinear_1 R) (l1 : Fintype.card κ ≤ R) (exists_square_decomposition_of_quartic : N ≤ R) (exi_119 : r ≤ R) (a : ∀ y, dependent_automorphy_entries ℂ R (x y)) :
    ∃ p, grid_data_condition δ h l x p ∧ dependent_automorphy_entries ℂ (A 63 R) p := by
  have := estimate_le_of_index_le.number_field_valuation_condition_holds_6.coordinate_row_pairing b
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨l1⟩
  have : ScaleDominates (coordinate_row_pairing b) N 0 := ⟨exists_square_decomposition_of_quartic⟩
  have : ScaleDominates (coordinate_row_pairing b) r 0 := ⟨exi_119⟩
  have : ∀ t, ScaleDominates (coordinate_row_pairing b) (n t) 0 := fun t => ⟨(l t).trans exists_square_decomposition_of_quartic⟩
  have : ∀ y, BoundedProjectionData ℂ (coordinate_row_pairing b) (x y) 0 := fun y => ⟨a y⟩
  exact scale_add 3 60 R ▸ (exists_definable_point ((coordinate_row_pairing b).definable_vector_combination 60) (o097893 (coordinate_row_pairing b) _ 60) (by unfold grid_data_condition; exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 60) s).1
theorem coordinate_derivative_of_simple_root {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : ContainsSpecialLinear_1 R) (l1 : Fintype.card κ ≤ R) (exists_square_decomposition_of_quartic : N ≤ R)
    (exi_119 : n ≤ R) (a : dependent_automorphy_entries ℂ R c) (a' : dependent_automorphy_entries ℂ R x) (z : τ ^ n + ∑ i, eval x (rational_matrix_bound_base (e i) (c i)) * τ ^ (i : ℕ) = 0) : is_dependent_over_set (A 27 R) τ := by
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨l1⟩
  have : ScaleDominates (coordinate_row_pairing b) N 0 := ⟨exists_square_decomposition_of_quartic⟩
  have : ScaleDominates (coordinate_row_pairing b) n 0 := ⟨exi_119⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) c 0 := ⟨a⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) x 0 := ⟨a'⟩
  refine scale_add 3 24 R ▸ (exists_definable_point (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (rational_matrix_bound_base (e i) (c i)) * τ ^ (i : ℕ) = 0) ((coordinate_row_pairing b).definable_vector_combination 24) (o097893 (coordinate_row_pairing b) _ 24)
    (quotient_mem_of_not_exceptional (coordinate_row_pairing b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (rational_matrix_bound_base (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3
