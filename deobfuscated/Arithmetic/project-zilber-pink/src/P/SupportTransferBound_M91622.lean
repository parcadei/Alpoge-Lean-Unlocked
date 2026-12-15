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
  have hΦ : PlaneCurveParametrizationData D i (s + s) fun x : ι ⊕ BranchedFiberData (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.branched_fiber_condition c _ (fun k => (hz (none, k)).exists_polynomial_lift_with_support Sum.inl) (fun k => (hy (false, k)).exists_polynomial_lift_with_support Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).exists_polynomial_lift_with_support Sum.inl) fun k => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr k)).mul
      (S.branched_fiber_condition c _ (fun k => (hz (none, k)).exists_polynomial_lift_with_support Sum.inl) (fun k => (hy (true, k)).exists_polynomial_lift_with_support Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).exists_polynomial_lift_with_support Sum.inl) fun k => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr k))
  refine hΦ.pol_100.mono ?_ fun u => rfl
  simp only [BranchedFiberData, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma fiber_factor_parametrization (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × BranchedFiberData x' w → F} (hz : ∀ k, depends_on_one_coordinate (z · k)) (hy : ∀ k, depends_on_one_coordinate (y · k)) :
    PlaneCurveParametrizationData D i ((2 * x' + 3) * s) fun u => branched_fiber_height_data S h b (z u) (y u) := by
  cases b
  · refine (S.parametrization_of_coordinate_dependence h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (PlaneCurveParametrizationData.line_estimate_of_local_max (joint_weight_eq_indicator hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma exists_combined_coordinate_family {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → DifferentialHeightData) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma sum_prod_eq_hat (c : Fin (x' + 1)) (y : Bool × Bool × BranchedFiberData x' w → F) :
    ∑ z, ∏ b, optional_fiber_height_data S c b z (fun q => y (b, q)) = hat S.P c (reindex_boolean_pairs y) := by
  refine (exists_combined_coordinate_family (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [reindex_boolean_pairs]
  ring

lemma sum_prod_eq_fiber_function (h : Bool) (y : Bool × Bool × BranchedFiberData x' w → F) :
    ∑ z, ∏ b, branched_fiber_height_data S h b z (fun q => y (b, q)) = S.G h (reindex_boolean_pairs y) := by
  simp only [branched_fiber_height_data, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [Ari_102.PolynomialEliminationData.sum_indicator_eq_mul]
  rfl

lemma sum_four_comm {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → DifferentialHeightData) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma hat_cut_out_in_weight (P : DifferentialHeightFunctional x' w) (c : Fin (x' + 1)) : CutOutInWeight_1 (fun q : Bool × Bool × BranchedFiberData x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (reindex_boolean_pairs y) := by
  have key : ∀ θ t₀ t₁, CutOutInWeight_1 (fun q : Bool × Bool × BranchedFiberData x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (weight_reindex_bilinear (fun q : BranchedFiberData x' w => ((false, false, q) : Bool × Bool × BranchedFiberData x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (weight_reindex_bilinear (fun q : BranchedFiberData x' w => ((true, true, q) : Bool × Bool × BranchedFiberData x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((cut_out_sum fun θ => cut_out_sum fun t₀ => cut_out_sum fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [sum_four_comm]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [reindex_boolean_pairs, mul_assoc]
    rfl
  · simp [Fintype.card_prod, BranchedFiberData]
    ring

lemma fiber_function_cut_out_in_weight (G : (Fin 4 → BranchedFiberData x' w → F) → DifferentialHeightData) : CutOutInWeight_1 (fun q : Bool × Bool × BranchedFiberData x' w => q.2.1) (2 * (x' * w))
    fun y => G (reindex_boolean_pairs y) := by
  have h := cut_out_diagonal (sd := fun q : Bool × Bool × BranchedFiberData x' w => q.2.1)
    (fun a : Bool × BranchedFiberData x' w => ((a.1, true, a.2) : Bool × Bool × BranchedFiberData x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => weight_reindex_bilinear (fun q : BranchedFiberData x' w => ((false, false, q) : Bool × Bool × BranchedFiberData x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, BranchedFiberData]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def bordered_coefficient_matrix : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => state_eval none (e c)) fun h => state_eval (some h) e'
lemma weight_bordered_left (c) : wt (bordered_coefficient_matrix e e' (.inl c)) = 2 * c + 1 := by
  simp only [bordered_coefficient_matrix, Sum.elim_inl]
  rw [weight_state_eval _ (e c).injective, log_deriv_empty_state]
  simp [Fintype.card_option, Fintype.card_prod]
lemma bordered_matrix_injective : (bordered_coefficient_matrix e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [weight_bordered_left, weight_bordered_left] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [bordered_coefficient_matrix, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (state_eq_of_eval_eq H) (by simp)
  · simp only [bordered_coefficient_matrix, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (state_eq_of_eval_eq H) (by simp)
  · simp only [bordered_coefficient_matrix, Sum.elim_inr] at H
    simpa using state_eq_of_eval_eq H

def branched_height_data (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × BranchedFiberData x' w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates a θ) * exists_independent_subfamily_span_eq (bordered_coefficient_matrix e e') a
    (Sum.elim (fun c => optional_fiber_height_data S c b (reindex_coefficients (e c) θ) y) fun h => branched_fiber_height_data S h b (reindex_coefficients e' θ) y)

lemma eval_bordered_matrix (m) (y : Bool × Bool × BranchedFiberData x' w → F) :
    ∑ θ, ∏ b, branched_height_data S e e' b (bordered_coefficient_matrix e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (reindex_boolean_pairs y)) (S.G · (reindex_boolean_pairs y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, branched_height_data S e e' b (bordered_coefficient_matrix e e' (.inl c)) θ (fun q => y (b, q)) =
        algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval none (e c)) θ) * ∏ b, optional_fiber_height_data S c b (reindex_coefficients (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [branched_height_data, extension_apply_of_injective (bordered_matrix_injective e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [bordered_coefficient_matrix, Sum.elim_inl]
      by_cases hj : differential_height_data_of_coordinates (state_eval none (e c)) θ
      · simp only [indicator_eq_one_of_true hj, one_mul]
      · simp only [indicator_eq_zero_of_not hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_state_eval_reindex none (e c).injective (fun z => ∏ b, optional_fiber_height_data S c b z (fun q => y (b, q))), sum_prod_eq_hat]
    rfl
  · have key : ∀ θ, ∏ b, branched_height_data S e e' b (bordered_coefficient_matrix e e' (.inr h)) θ (fun q => y (b, q)) =
        algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval (some h) e') θ) * ∏ b, branched_fiber_height_data S h b (reindex_coefficients e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [branched_height_data, extension_apply_of_injective (bordered_matrix_injective e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [bordered_coefficient_matrix, Sum.elim_inr]
      by_cases hj : differential_height_data_of_coordinates (state_eval (some h) e') θ
      · simp only [indicator_eq_one_of_true hj, one_mul]
      · simp only [indicator_eq_zero_of_not hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_state_eval_reindex (some h) e'.injective (fun z => ∏ b, branched_fiber_height_data S h b z (fun q => y (b, q))), sum_prod_eq_fiber_function]
    rfl

lemma exists_bordered_height_data {b a θ y} (h : branched_height_data S e e' b a θ y ≠ 0) : differential_height_data_of_coordinates a θ ∧ ∃ m, a = bordered_coefficient_matrix e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (indicator_eq_zero_of_not hj), exists_polar_state_of_ne_zero (right_ne_zero_of_mul h)⟩
lemma exists_bordered_matrix {a} {y : Bool × Bool × BranchedFiberData x' w → F}
    (h : ∑ θ, ∏ b, branched_height_data S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = bordered_coefficient_matrix e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (exists_bordered_height_data S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem support_transfer_bound (hx : x' ≤ x) (hs : w ≤ s) : monomial_parameter_condition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, PlaneCurveParametrizationData D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BranchedFiberData x' w → F =>
        branched_height_data S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((differential_indicator_weight_bound (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BranchedFiberData x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _) fun k => depends_on_one_coordinate.exists_complex_lattice_realization _).mul
      (polar_state_weight_bound (polar_state_value := bordered_coefficient_matrix e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => optional_fiber_height_data S c b (reindex_coefficients (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => branched_fiber_height_data S h b (reindex_coefficients e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact hat_factor_parametrization (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BranchedFiberData x' w)
          S hs c b (fun k => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr (.inr (e c k.1), k.2)))) fun k => depends_on_one_coordinate.exists_complex_lattice_realization (.inr k)
      · exact fiber_factor_parametrization (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BranchedFiberData x' w)
          S hs t b (fun k => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr (.inr (e' k.1), k.2)))) fun k => depends_on_one_coordinate.exists_complex_lattice_realization (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => branched_height_data S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨blo_104, m, hm⟩ := exists_bordered_height_data S e e' h
    replace hm : a = bordered_coefficient_matrix e e' m := hm
    subst hm
    refine ⟨fun j k hj => blo_104 (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [bordered_coefficient_matrix, log_deriv_empty_state]
    · simp [bordered_coefficient_matrix, log_deriv_state_eval_some]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (reindex_boolean_pairs y 0 = reindex_boolean_pairs y 2 ∧ reindex_boolean_pairs y 1 = reindex_boolean_pairs y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.exi_200 (reindex_boolean_pairs y) using 1
    funext t
    refine (sum_eq_sum_polar_state (f := fun a => algebraic_independent_of_adjoin_eq_top (assignment_compatible a t) * ∑ θ, ∏ b, branched_height_data S e e' b a θ fun q => y (b, q))
      (bordered_matrix_injective e e') fun a ha => exists_bordered_matrix S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [eval_bordered_matrix]
    rw [Fintype.sum_sum_type]
    simp only [bordered_coefficient_matrix, Sum.elim_inl, Sum.elim_inr, state_eval_compatible_iff]
    exact assignment_indicator_factorization t _ _
  · intro a
    by_cases ha : ∃ m, a = bordered_coefficient_matrix e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((hat_cut_out_in_weight S.P c).congr fun y => eval_bordered_matrix S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [weight_bordered_left]
        simp only [bordered_coefficient_matrix, Sum.elim_inl, log_deriv_empty_state]
        push_cast
        ring
      · refine ((fiber_function_cut_out_in_weight (S.G t)).congr fun y => eval_bordered_matrix S e e' (.inr t) y).mono ?_
        simp only [bordered_coefficient_matrix, Sum.elim_inr]
        rw [weight_state_eval _ e'.injective, log_deriv_state_eval_some]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun y => ?_
      by_contra eva_108
      exact ha (exists_bordered_matrix S e e' eva_108)

end
end Ari_102.PolynomialEliminationData.finite_window
