module

public import P.ExistsIndependentSubfamilySpanEq_M22134
public import P.IteratedIdealBounds_M93054

@[expose] public section

namespace Ari_102.PolynomialEliminationData.finite_window
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : MonomialParameters} {ι : Type}

def reindex_boolean_pairs (y : Bool × Bool × BranchedFiberData x' w → F) : Fin 4 → BranchedFiberData x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def optional_fiber_height_data (S : IteratedIdealBounds D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × BranchedFiberData x' w → F) : DifferentialHeightData :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def branched_fiber_height_data (S : IteratedIdealBounds D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × BranchedFiberData x' w → F) : DifferentialHeightData :=
  cond b (algebraic_independent_of_adjoin_eq_top (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : IteratedIdealBounds D i p x' w s)

lemma hat_factor_parametrization [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × BranchedFiberData x' w → F} (hz : ∀ k, depends_on_one_coordinate (z · k))
    (hy : ∀ k, depends_on_one_coordinate (y · k)) : PlaneCurveParametrizationData D i ((2 * x' + 3) * s) fun u => optional_fiber_height_data S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), PlaneCurveParametrizationData D i s fun u : ι ⊕ BranchedFiberData (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.branched_fiber_condition c v (fun _ => (hz _).exists_polynomial_lift_with_support _) (fun _ => (hy _).exists_polynomial_lift_with_support _) (fun _ => (hz _).exists_polynomial_lift_with_support _) fun _ => .exists_complex_lattice_realization _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).pol_100.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma fiber_factor_parametrization (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × BranchedFiberData x' w → F} (hz : ∀ k, depends_on_one_coordinate (z · k)) (hy : ∀ k, depends_on_one_coordinate (y · k)) :
    PlaneCurveParametrizationData D i ((2 * x' + 3) * s) fun u => branched_fiber_height_data S h b (z u) (y u) := by
  cases b
  · refine (S.parametrization_of_coordinate_dependence h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (PlaneCurveParametrizationData.line_estimate_of_local_max (joint_weight_eq_indicator hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma exists_combined_coordinate_family {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → DifferentialHeightData) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma sum_prod_eq_hat (c : Fin (x' + 1)) (y : Bool × Bool × BranchedFiberData x' w → F) :
    ∑ z, ∏ b, optional_fiber_height_data S c b z (fun q => y (b, q)) = hat S.P c (reindex_boolean_pairs y) := by
  rw [hat, ← exists_combined_coordinate_family]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, optional_fiber_height_data, optional_fiber_height_data, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [reindex_boolean_pairs, cond, Matrix.cons_val]
  ring

lemma sum_prod_eq_fiber_function (h : Bool) (y : Bool × Bool × BranchedFiberData x' w → F) :
    ∑ z, ∏ b, branched_fiber_height_data S h b z (fun q => y (b, q)) = S.G h (reindex_boolean_pairs y) := by
  simp only [Fintype.prod_bool, branched_fiber_height_data, cond, sum_indicator_eq_mul]
  rfl

lemma sum_four_comm {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → DifferentialHeightData) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma hat_cut_out_in_weight (P : DifferentialHeightFunctional x' w) (c : Fin (x' + 1)) : CutOutInWeight_1 (fun q : Bool × Bool × BranchedFiberData x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (reindex_boolean_pairs y) := by
  refine ((cut_out_sum fun θ => cut_out_sum fun t₀ => cut_out_sum fun t₁ =>
    (weight_reindex_bilinear (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (weight_reindex_bilinear (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_four_comm _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma fiber_function_cut_out_in_weight (G : (Fin 4 → BranchedFiberData x' w → F) → DifferentialHeightData) : CutOutInWeight_1 (fun q : Bool × Bool × BranchedFiberData x' w => q.2.1) (2 * (x' * w))
    fun y => G (reindex_boolean_pairs y) :=
  (cut_out_diagonal (fun q : Bool × BranchedFiberData x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    weight_reindex_bilinear (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def bordered_coefficient_matrix : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => state_eval none (e c)) fun h => state_eval (some h) e'
lemma weight_bordered_left (c) : wt (bordered_coefficient_matrix e e' (.inl c)) = 2 * c + 1 := by
  simp [bordered_coefficient_matrix, weight_state_eval none (e c).injective, log_deriv_empty_state]
lemma bordered_matrix_injective : (bordered_coefficient_matrix e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (weight_bordered_left e e' c).symm.trans ((congrArg wt k).trans (weight_bordered_left e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases state_eq_of_eval_eq k
  · cases state_eq_of_eval_eq k
  · cases state_eq_of_eval_eq k; rfl

def branched_height_data (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × BranchedFiberData x' w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates a θ) * exists_independent_subfamily_span_eq (bordered_coefficient_matrix e e') a
    (Sum.elim (fun c => optional_fiber_height_data S c b (reindex_coefficients (e c) θ) y) fun h => branched_fiber_height_data S h b (reindex_coefficients e' θ) y)

lemma eval_bordered_matrix (m) (y : Bool × Bool × BranchedFiberData x' w → F) :
    ∑ θ, ∏ b, branched_height_data S e e' b (bordered_coefficient_matrix e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (reindex_boolean_pairs y)) (S.G · (reindex_boolean_pairs y)) := by
  simp only [branched_height_data, extension_apply_of_injective (bordered_matrix_injective e e'), prod_mul_distrib, prod_indicator_eq_indicator_forall, forall_const]
  rcases m with c | h
  · exact (sum_state_eval_reindex none (e c).injective fun z => ∏ b, optional_fiber_height_data S c b z fun q => y (b, q)).trans (sum_prod_eq_hat ..)
  · exact (sum_state_eval_reindex (some h) e'.injective fun z => ∏ b, branched_fiber_height_data S h b z fun q => y (b, q)).trans (sum_prod_eq_fiber_function ..)

lemma exists_bordered_height_data {b a θ y} (h : branched_height_data S e e' b a θ y ≠ 0) : differential_height_data_of_coordinates a θ ∧ ∃ m, a = bordered_coefficient_matrix e e' m :=
  ⟨of_indicator_ne_zero (left_ne_zero_of_mul h), exists_polar_state_of_ne_zero (right_ne_zero_of_mul h)⟩
lemma exists_bordered_matrix {a} {y : Bool × Bool × BranchedFiberData x' w → F}
    (h : ∑ θ, ∏ b, branched_height_data S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = bordered_coefficient_matrix e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (exists_bordered_height_data S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem support_transfer_bound (hx : x' ≤ x) (hs : w ≤ s) : monomial_parameter_condition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have operator_family_lipschitz_bound : ∀ b, PlaneCurveParametrizationData D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => branched_height_data S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((differential_indicator_weight_bound (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _).mul (polar_state_weight_bound (s := (2 * x' + 3) * s) (fun _ => .exists_complex_lattice_realization _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [hat_factor_parametrization S hs c b (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _,
        fiber_factor_parametrization S hs h b (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (operator_family_lipschitz_bound b).1, fun b => (operator_family_lipschitz_bound b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := exists_bordered_height_data S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(log_deriv_empty_state _).trans_le zero_le_one, (log_deriv_state_eval_some ..).le]
  · have := S.exi_200 (reindex_boolean_pairs y)
    convert this using 1
    · simp [reindex_boolean_pairs, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_sum_polar_state (bordered_matrix_injective e e') fun a h => exists_bordered_matrix S e e' (right_ne_zero_of_mul h)]
      simp only [eval_bordered_matrix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [bordered_coefficient_matrix, Sum.elim_inl, Sum.elim_inr, state_eval_compatible_iff, assignment_indicator_factorization]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = bordered_coefficient_matrix e e' m
    swap
    · exact CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun y => by_contra fun k => q (exists_bordered_matrix S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((hat_cut_out_in_weight S.P c).mono (le_of_eq ?_)).congr fun y => eval_bordered_matrix ..
      rw [weight_bordered_left, show wed_100 (bordered_coefficient_matrix e e' (.inl c)) = 0 from log_deriv_empty_state _]
      push_cast; ring
    · refine ((fiber_function_cut_out_in_weight (S.G h)).mono ?_).congr fun y => eval_bordered_matrix ..
      have h1 : wed_100 (bordered_coefficient_matrix e e' (.inr h)) = 1 := log_deriv_state_eval_some ..
      have h2 : wt (bordered_coefficient_matrix e e' (.inr h)) = _ := weight_state_eval _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, log_deriv_state_eval_some, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end Ari_102.PolynomialEliminationData.finite_window
