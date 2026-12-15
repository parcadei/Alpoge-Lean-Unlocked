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
variable [Val] {D i x w s : ℕ} {p : MonomialParameters} {ι : Type}

def four_branch_family (y : Bool → BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) : Fin 4 → BranchedFiberData x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def branched_differential_height_data (S : IteratedIdealBounds D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : BranchedFiberData x w → F)
    (f₁ : BranchedFiberData c w → F) (t₁ : BranchedFiberData (x + 1 - c) w → F) (t : Bool × BranchedFiberData x w → F) : DifferentialHeightData :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def branched_height_data_1 (S : IteratedIdealBounds D i p x w s) (h b : Bool) (z y : BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) : DifferentialHeightData :=
  cond b (algebraic_independent_of_adjoin_eq_top (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : IteratedIdealBounds D i p x w s)

lemma branch_factor_parametrization [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → BranchedFiberData x w → F} {f₁ : (ι → F) → BranchedFiberData c w → F} {t₁ : (ι → F) → BranchedFiberData (x + 1 - c) w → F}
    {t : (ι → F) → Bool × BranchedFiberData x w → F} (hθ : ∀ k, depends_on_one_coordinate (θ · k)) (hy : ∀ k, depends_on_one_coordinate (y · k)) (hf : ∀ k, depends_on_one_coordinate (f₁ · k))
    (ht₁ : ∀ k, depends_on_one_coordinate (t₁ · k)) (ht : ∀ k, depends_on_one_coordinate (t · k)) :
    PlaneCurveParametrizationData D i ((x + 4) * s) fun u => branched_differential_height_data S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.branched_fiber_condition c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ BranchedFiberData c w) ⊕ BranchedFiberData (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : BranchedFiberData c w, depends_on_one_coordinate fun u : κ → F => u (.inl (.inr q)) := fun _ => .exists_complex_lattice_realization _
  have v1 : ∀ q : BranchedFiberData (x + 1 - c) w, depends_on_one_coordinate fun u : κ → F => u (.inr q) := fun _ => .exists_complex_lattice_realization _
  refine (((S.branched_fiber_condition c 0 (fun k => (hθ ((), k)).exists_polynomial_lift_with_support r) (fun k => (hy k).exists_polynomial_lift_with_support r) v0 v1).mul
    (S.branched_fiber_condition c 1 (fun k => (hθ ((), k)).exists_polynomial_lift_with_support r) (fun k => (ht (false, k)).exists_polynomial_lift_with_support r) v0 fun k => (ht₁ k).exists_polynomial_lift_with_support r)).mul
    (S.branched_fiber_condition c 3 (fun k => (hθ ((), k)).exists_polynomial_lift_with_support r) (fun k => (ht (true, k)).exists_polynomial_lift_with_support r) (fun k => (hf k).exists_polynomial_lift_with_support r)
      v1)).pol_100.pol_100.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma parametrization_of_coordinate_bounds (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → BranchedFiberData x w → F} {t : (ι → F) → Bool × BranchedFiberData x w → F}
    (hz : ∀ k, depends_on_one_coordinate (z · k)) (hy : ∀ k, depends_on_one_coordinate (y · k)) (ht : ∀ k, depends_on_one_coordinate (t · k)) :
    PlaneCurveParametrizationData D i ((x + 4) * s) fun u => branched_height_data_1 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.parametrization_of_coordinate_dependence h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (PlaneCurveParametrizationData.line_estimate_of_local_max (joint_weight_eq_indicator hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma sum_prod_branch_factors (c : Fin (x + 1)) (y : Bool → BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, branched_differential_height_data S c b θ (y b) f₁ t₁ t = hat S.P c (four_branch_family y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, branched_differential_height_data, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma sum_prod_constraint_factors (h : Bool) (y : Bool → BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) :
    ∑ z, ∏ b, branched_height_data_1 S h b z (y b) t = S.G h (four_branch_family y t) := by
  simp only [Fintype.prod_bool, branched_height_data_1, cond, sum_indicator_eq_mul]
  rfl

def exists_multiple_of_eigenvalue_mem (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def paired_coordinate_value_1 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := algebraic_independent_of_adjoin_eq_top (exists_multiple_of_eigenvalue_mem c q.1 = q.2)
def circuit_assignment_condition (m : Bool × Fin (x + 2) → F) (σ : HomogeneousMonomialCircuit x w → F) : Prop := ∀ q : HomogeneousMonomialCircuit x w, m (q.1, q.2.1) = 0 → σ q = 0
def relation_shift_1 (c : Fin (x + 1)) (q : BranchedFiberData c w) : HomogeneousMonomialCircuit x w := (true, ⟨exists_multiple_of_eigenvalue_mem c true, q⟩)
def monomial_circuit_of_branch (c : Fin (x + 1)) (q : BranchedFiberData (x + 1 - c) w) : HomogeneousMonomialCircuit x w := (false, ⟨exists_multiple_of_eigenvalue_mem c false, q⟩)

lemma sum_assignments_eq_double_sum (c : Fin (x + 1)) (H : (BranchedFiberData c w → F) → (BranchedFiberData (x + 1 - c) w → F) → DifferentialHeightData) :
    ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (paired_coordinate_value_1 c) σ) * H (fun q => σ (relation_shift_1 c q)) (fun q => σ (monomial_circuit_of_branch c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (relation_shift_1 c) (monomial_circuit_of_branch c) : _ → HomogeneousMonomialCircuit x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := sum_extend_relation_terms 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_pi_sum_type_mul] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (indicator_congr (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (indicator_eq_zero_iff.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma zero_circuit_indicator_mul (r : DifferentialHeightData) : ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 σ) * r = r := by
  simp only [circuit_assignment_condition, Pi.zero_apply, forall_const, ← funext_iff, sum_indicator_eq_mul]
lemma card_monomial_circuit_le_1 : card (HomogeneousMonomialCircuit x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def branch_coefficient_matrix : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (state_eval none fun _ : Unit => Fin.last x) (paired_coordinate_value_1 c))
    fun h => Sum.elim (state_eval (some h) Fin.castSucc) 0
lemma sum_elim_injective {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma assignment_pair_apply : (branch_coefficient_matrix (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := indicator_eq_one_iff.1 ((congrFun (sum_elim_injective k).2 (true, exists_multiple_of_eigenvalue_mem c true)).symm.trans (indicator_eq_one_of_true rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases state_eq_of_eval_eq (sum_elim_injective k).1
  · cases state_eq_of_eval_eq (sum_elim_injective k).1
  · cases state_eq_of_eval_eq (sum_elim_injective k).1; rfl

def circuit_height_data (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : BranchedFiberData x w → F) (σ : HomogeneousMonomialCircuit x w → F) (t : Bool × BranchedFiberData x w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (fun j => u (.inl j)) θ) * algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (fun j => u (.inr j)) σ) * exists_independent_subfamily_span_eq branch_coefficient_matrix u
    (Sum.elim (fun c => branched_differential_height_data S c b (reindex_coefficients (fun _ => Fin.last x) θ) y (fun q => σ (relation_shift_1 c q)) (fun q => σ (monomial_circuit_of_branch c q)) t)
      fun h => branched_height_data_1 S h b (reindex_coefficients Fin.castSucc θ) y t)

lemma exists_assignment_pair {b u θ y σ t} (h : circuit_height_data S b u θ y σ t ≠ 0) :
    differential_height_data_of_coordinates (fun j => u (.inl j)) θ ∧ circuit_assignment_condition (fun j => u (.inr j)) σ ∧ ∃ m, u = branch_coefficient_matrix m :=
  ⟨of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)), of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    exists_polar_state_of_ne_zero (right_ne_zero_of_mul h)⟩

variable (y : Bool → BranchedFiberData x w → F) (σ : Bool → HomogeneousMonomialCircuit x w → F) (t : Bool × BranchedFiberData x w → F)
lemma sum_prod_circuit_shift (c) : ∑ θ, ∏ b, circuit_height_data S b (branch_coefficient_matrix (.inl c)) θ (y b) (σ b) t =
    (∏ b, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (paired_coordinate_value_1 c) (σ b))) *
      ∑ θ, ∏ b, branched_differential_height_data S c b θ (y b) (fun q => σ b (relation_shift_1 c q)) (fun q => σ b (monomial_circuit_of_branch c q)) t := by
  rw [← sum_state_eval_reindex (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [circuit_height_data, extension_apply_of_injective assignment_pair_apply, prod_mul_distrib, prod_indicator_eq_indicator_forall (X := Bool) fun _ => differential_height_data_of_coordinates _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_prod_circuit_factor (h) : ∑ θ, ∏ b, circuit_height_data S b (branch_coefficient_matrix (.inr h)) θ (y b) (σ b) t =
    (∏ b, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 (σ b))) * S.G h (four_branch_family y t) := by
  rw [← sum_prod_constraint_factors, ← sum_state_eval_reindex (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [circuit_height_data, extension_apply_of_injective assignment_pair_apply, prod_mul_distrib, prod_indicator_eq_indicator_forall (X := Bool) fun _ => differential_height_data_of_coordinates _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma elimination_term_eq (m) : ∑ θ, ∑ σ, ∏ b, circuit_height_data S b (branch_coefficient_matrix m) θ (y b) σ t =
    m.elim (hat S.P · (four_branch_family y t)) (S.G · (four_branch_family y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [sum_prod_circuit_shift S y (fun _ => _), prod_indicator_eq_indicator_forall, forall_const]
    rw [sum_assignments_eq_double_sum c fun f₁ t₁ => ∑ θ, ∏ b, branched_differential_height_data S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← sum_prod_branch_factors]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_prod_circuit_factor S y (fun _ => _), prod_indicator_eq_indicator_forall, forall_const, zero_circuit_indicator_mul, Sum.elim_inr]

abbrev branch_flag (x w : ℕ) (h : Bool) : Bool × (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) ⊕ Bool × BranchedFiberData x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma circuit_assignment_cut (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeight_1 (branch_flag x w h) 0 fun Y => ∏ b, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition m fun q => Y (.inl (b, .inr q))) :=
  ((CutOutInWeight_1.witt_filtration_finset_prod fun b => CutOutInWeight_1.witt_filtration_finset_prod fun q : HomogeneousMonomialCircuit x w => cut_out_in_weight_zero_reindex (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => algebraic_independent_of_adjoin_eq_top (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_indicator_eq_indicator_forall, circuit_assignment_condition]

lemma shifted_relation_parametrization (h : Bool) (c : Fin (x + 1)) : CutOutInWeight_1 (branch_flag x w h) ((x + 1 - exists_multiple_of_eigenvalue_mem c h) * w + w) fun Y =>
    ∑ θ, ∏ b, branched_differential_height_data S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (relation_shift_1 c q))))
      (fun q => Y (.inl (b, .inr (monomial_circuit_of_branch c q)))) fun q => Y (.inr q) := by
  refine (cut_out_sum (b := (x + 1 - exists_multiple_of_eigenvalue_mem c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have mul_106 := cut_out_in_weight_zero (sd := branch_flag x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (relation_shift_1 c q)))
    (fun q => .inl (true, .inr (monomial_circuit_of_branch c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have shifted_commutator_sandwich_eq_zero := fun f₀ => weight_reindex_bilinear (sd := branch_flag x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (monomial_circuit_of_branch c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have h_loc_1206 := fun f₀ => cut_out_in_weight_zero (sd := branch_flag x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (relation_shift_1 c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((mul_106.mul (cut_out_sum fun f₀ => (shifted_commutator_sandwich_eq_zero f₀).mul (h_loc_1206 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [exists_multiple_of_eigenvalue_mem, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun t₀ => weight_reindex_bilinear (sd := branch_flag x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (relation_shift_1 c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have h_loc_3087 := fun t₀ => cut_out_in_weight_zero (sd := branch_flag x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (monomial_circuit_of_branch c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((mul_106.mul (cut_out_sum fun t₀ => (h_loc_3087 t₀).mul (ad_mul_vec_eq_inclusion_mul_ad_mul_projection t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [exists_multiple_of_eigenvalue_mem, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma combined_constraint_parametrization (h : Bool) (G : (Fin 4 → BranchedFiberData x w → F) → DifferentialHeightData) : CutOutInWeight_1 (branch_flag x w h) (x * w) fun Y =>
    G (four_branch_family (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (BranchedFiberData x w → F) → (Bool × BranchedFiberData x w → F) → (BranchedFiberData x w → F) → DifferentialHeightData) =>
    (cut_out_diagonal (sd := branch_flag x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      weight_reindex_bilinear (fun q : Bool × BranchedFiberData x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma circuit_factor_parametrization [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → BranchedFiberData x w → F} {σ : (ι → F) → HomogeneousMonomialCircuit x w → F}
    {t : (ι → F) → Bool × BranchedFiberData x w → F} (hu : ∀ k, depends_on_one_coordinate (u · k)) (hθ : ∀ k, depends_on_one_coordinate (θ · k)) (hy : ∀ k, depends_on_one_coordinate (y · k))
    (hσ : ∀ k, depends_on_one_coordinate (σ · k)) (ht : ∀ k, depends_on_one_coordinate (t · k)) :
    PlaneCurveParametrizationData D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => circuit_height_data S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((differential_indicator_weight_bound (fun j => hu (.inl j)) hθ).mul (PlaneCurveParametrizationData.line_estimate_of_local_max (joint_weight_filtration_forall fun q : HomogeneousMonomialCircuit x w =>
    joint_weight_filtration_ternary (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (polar_state_weight_bound (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [branch_factor_parametrization S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      parametrization_of_coordinate_bounds S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_monomial_circuit_le_1 (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (HomogeneousMonomialCircuit x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma selector_weight_le_one (c : Fin (x + 1)) (h : Bool) : wt (fun c' => paired_coordinate_value_1 c (h, c')) ≤ 1 := by
  simp [wt, paired_coordinate_value_1, indicator_eq_one_iff, filter_eq]

private lemma branch_factor_true {c θ y f₁ t₁ t} :
    branched_differential_height_data S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma constraint_factor_true {h z y t} : branched_height_data_1 S h true z y t = algebraic_independent_of_adjoin_eq_top (z = y) := (rfl)
private lemma circuit_true_independent_of_tail {u θ y σ t t'} : circuit_height_data S true u θ y σ t = circuit_height_data S true u θ y σ t' := by
  simp only [circuit_height_data, branch_factor_true, constraint_factor_true]

include S in
theorem uniform_support_bound_1 (hs : w ≤ s) : monomial_parameter_condition_2 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have operator_family_lipschitz_bound := fun b => circuit_factor_parametrization S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _)
    (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _
  refine ⟨_, fun b => (operator_family_lipschitz_bound b).1, fun b => (operator_family_lipschitz_bound b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact circuit_true_independent_of_tail S
  · obtain ⟨h1, h2, n, e⟩ := exists_assignment_pair S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective e
    · simp [selector_weight_le_one, log_deriv_empty_state, weight_state_eval none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [weight_state_eval _ (Fin.castSucc_injective x), log_deriv_state_eval_some]
  · have := S.exi_200 (four_branch_family y t)
    convert this using 1
    · simp [four_branch_family, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_pi_sum_type_mul fun u => algebraic_independent_of_adjoin_eq_top (assignment_compatible (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, circuit_height_data S b u θ (y b) σ t).symm.trans ?_
      rw [sum_eq_sum_polar_state assignment_pair_apply fun u h => ?_]
      · simp only [elimination_term_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [branch_coefficient_matrix, Sum.elim_inl, Sum.elim_inr, state_eval_compatible_iff, assignment_indicator_factorization]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (exists_assignment_pair S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = branch_coefficient_matrix n
    swap
    · refine CutOutInWeight_1.exists_bounded_local_ideal_expansion.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (exists_assignment_pair S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective e
    · refine (((circuit_assignment_cut h _).mul (shifted_relation_parametrization S h c)).mono (le_of_eq ?_)).congr fun Y => sum_prod_circuit_shift S ..
      simp only [paired_coordinate_value_1, indicator_eq_one_iff, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((circuit_assignment_cut h _).mul (combined_constraint_parametrization h (S.G h'))).mono ?_).congr fun Y => sum_prod_circuit_factor S ..
      simp

end
end Ari_102.PolynomialEliminationData.finite_window
