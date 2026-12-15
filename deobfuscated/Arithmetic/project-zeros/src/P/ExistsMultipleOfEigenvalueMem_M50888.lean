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
  · have hΨ : PlaneCurveParametrizationData D i (s + s + s) fun v : (ι ⊕ BranchedFiberData c w) ⊕ BranchedFiberData (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.branched_fiber_condition c 0 (fun k => (hθ ((), k)).exists_polynomial_lift_with_support _) (fun k => (hy k).exists_polynomial_lift_with_support _) (fun q => depends_on_one_coordinate.exists_complex_lattice_realization _) fun q => depends_on_one_coordinate.exists_complex_lattice_realization _).mul
        (S.branched_fiber_condition c 1 (fun k => (hθ ((), k)).exists_polynomial_lift_with_support _) (fun k => (ht (false, k)).exists_polynomial_lift_with_support _) (fun q => depends_on_one_coordinate.exists_complex_lattice_realization _)
          fun k => (ht₁ k).exists_polynomial_lift_with_support _)).mul
        (S.branched_fiber_condition c 3 (fun k => (hθ ((), k)).exists_polynomial_lift_with_support _) (fun k => (ht (true, k)).exists_polynomial_lift_with_support _) (fun k => (hf k).exists_polynomial_lift_with_support _)
          fun q => depends_on_one_coordinate.exists_complex_lattice_realization _)
    refine hΨ.pol_100.pol_100.mono ?_ fun u => rfl
    simp only [BranchedFiberData, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.branched_fiber_condition c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma parametrization_of_coordinate_bounds (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → BranchedFiberData x w → F} {t : (ι → F) → Bool × BranchedFiberData x w → F}
    (hz : ∀ k, depends_on_one_coordinate (z · k)) (hy : ∀ k, depends_on_one_coordinate (y · k)) (ht : ∀ k, depends_on_one_coordinate (t · k)) :
    PlaneCurveParametrizationData D i ((x + 4) * s) fun u => branched_height_data_1 S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.parametrization_of_coordinate_dependence h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (PlaneCurveParametrizationData.line_estimate_of_local_max (joint_weight_eq_indicator hz hy)).mono (by simp only [BranchedFiberData, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma sum_prod_branch_factors (c : Fin (x + 1)) (y : Bool → BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, branched_differential_height_data S c b θ (y b) f₁ t₁ t = hat S.P c (four_branch_family y t) := by
  simp only [hat, Fintype.prod_bool, branched_differential_height_data, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma sum_prod_constraint_factors (h : Bool) (y : Bool → BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) :
    ∑ z, ∏ b, branched_height_data_1 S h b z (y b) t = S.G h (four_branch_family y t) := by
  simp only [Fintype.prod_bool, branched_height_data_1, Bool.cond_true, Bool.cond_false, sum_indicator_eq_mul]
  rfl

def exists_multiple_of_eigenvalue_mem (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def paired_coordinate_value_1 (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := algebraic_independent_of_adjoin_eq_top (exists_multiple_of_eigenvalue_mem c q.1 = q.2)
def circuit_assignment_condition (m : Bool × Fin (x + 2) → F) (σ : HomogeneousMonomialCircuit x w → F) : Prop := ∀ q : HomogeneousMonomialCircuit x w, m (q.1, q.2.1) = 0 → σ q = 0
def relation_shift_1 (c : Fin (x + 1)) (q : BranchedFiberData c w) : HomogeneousMonomialCircuit x w := (true, ⟨exists_multiple_of_eigenvalue_mem c true, q⟩)
def monomial_circuit_of_branch (c : Fin (x + 1)) (q : BranchedFiberData (x + 1 - c) w) : HomogeneousMonomialCircuit x w := (false, ⟨exists_multiple_of_eigenvalue_mem c false, q⟩)

lemma sum_assignments_eq_double_sum (c : Fin (x + 1)) (H : (BranchedFiberData c w → F) → (BranchedFiberData (x + 1 - c) w → F) → DifferentialHeightData) :
    ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (paired_coordinate_value_1 c) σ) * H (fun q => σ (relation_shift_1 c q)) (fun q => σ (monomial_circuit_of_branch c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (relation_shift_1 (w := w) c) (monomial_circuit_of_branch c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [relation_shift_1, monomial_circuit_of_branch] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : HomogeneousMonomialCircuit x w → F,
      circuit_assignment_condition (paired_coordinate_value_1 c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (relation_shift_1 c) (monomial_circuit_of_branch c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [paired_coordinate_value_1, indicator_eq_zero_iff, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (∀ q, (¬ ∃ a, Sum.elim (relation_shift_1 c) (monomial_circuit_of_branch c) a = q) → σ q = 0) *
        (fun g : BranchedFiberData c w ⊕ BranchedFiberData (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (relation_shift_1 c) (monomial_circuit_of_branch c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [indicator_congr (key σ)]; rfl
    _ = ∑ g : BranchedFiberData c w ⊕ BranchedFiberData (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) := 
        sum_extend_relation_terms (0 : F) _ hp fun g : BranchedFiberData c w ⊕ BranchedFiberData (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [sum_pi_sum_type_mul]; rfl
lemma zero_circuit_indicator_mul (r : DifferentialHeightData) : ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 σ) * r = r := by
  calc ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 σ) * r = ∑ σ : HomogeneousMonomialCircuit x w → F, algebraic_independent_of_adjoin_eq_top (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [indicator_congr (show circuit_assignment_condition 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := sum_indicator_eq_mul 0 fun _ => r
lemma card_monomial_circuit_le_1 : card (HomogeneousMonomialCircuit x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (BranchedFiberData c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [BranchedFiberData, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def branch_coefficient_matrix : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (state_eval none fun _ : Unit => Fin.last x) (paired_coordinate_value_1 c))
    fun h => Sum.elim (state_eval (some h) Fin.castSucc) 0
lemma sum_elim_injective {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma assignment_pair_apply : (branch_coefficient_matrix (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [branch_coefficient_matrix, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := sum_elim_injective e
  · have h1 := congrFun e2 (true, exists_multiple_of_eigenvalue_mem c true)
    simp only [paired_coordinate_value_1, indicator_true] at h1
    have h2 := indicator_eq_one_iff.1 h1.symm
    simp only [exists_multiple_of_eigenvalue_mem, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (state_eq_of_eval_eq e1) (by simp)
  · exact absurd (state_eq_of_eval_eq e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (state_eq_of_eval_eq e1))

def circuit_height_data (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : BranchedFiberData x w → F) (σ : HomogeneousMonomialCircuit x w → F) (t : Bool × BranchedFiberData x w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (fun j => u (.inl j)) θ) * algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (fun j => u (.inr j)) σ) * exists_independent_subfamily_span_eq branch_coefficient_matrix u
    (Sum.elim (fun c => branched_differential_height_data S c b (reindex_coefficients (fun _ => Fin.last x) θ) y (fun q => σ (relation_shift_1 c q)) (fun q => σ (monomial_circuit_of_branch c q)) t)
      fun h => branched_height_data_1 S h b (reindex_coefficients Fin.castSucc θ) y t)

lemma exists_assignment_pair {b u θ y σ t} (h : circuit_height_data S b u θ y σ t ≠ 0) :
    differential_height_data_of_coordinates (fun j => u (.inl j)) θ ∧ circuit_assignment_condition (fun j => u (.inr j)) σ ∧ ∃ m, u = branch_coefficient_matrix m := by
  unfold circuit_height_data at h
  exact ⟨of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h)), of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    exists_polar_state_of_ne_zero (right_ne_zero_of_mul h)⟩

variable (y : Bool → BranchedFiberData x w → F) (σ : Bool → HomogeneousMonomialCircuit x w → F) (t : Bool × BranchedFiberData x w → F)
lemma sum_prod_circuit_shift (c) : ∑ θ, ∏ b, circuit_height_data S b (branch_coefficient_matrix (.inl c)) θ (y b) (σ b) t =
    (∏ b, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (paired_coordinate_value_1 c) (σ b))) *
      ∑ θ, ∏ b, branched_differential_height_data S c b θ (y b) (fun q => σ b (relation_shift_1 c q)) (fun q => σ b (monomial_circuit_of_branch c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← sum_state_eval_reindex (w := w) none he fun z => ∏ b, branched_differential_height_data S c b z (y b) (fun q => σ b (relation_shift_1 c q)) (fun q => σ b (monomial_circuit_of_branch c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, circuit_height_data S b (branch_coefficient_matrix (.inl c)) θ (y b) (σ b) t = algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval none fun _ : Unit => Fin.last x) θ) *
      algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (paired_coordinate_value_1 c) (σ b)) *
        branched_differential_height_data S c b (reindex_coefficients (fun _ => Fin.last x) θ) (y b) (fun q => σ b (relation_shift_1 c q)) (fun q => σ b (monomial_circuit_of_branch c q)) t := by
    intro b; rw [circuit_height_data, extension_apply_of_injective assignment_pair_apply]; rfl
  have blo_104 : (algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval none fun _ : Unit => Fin.last x) θ) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval none fun _ : Unit => Fin.last x) θ) * algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval none fun _ : Unit => Fin.last x) θ) := by
    rw [indicator_mul_indicator, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [blo_104]
  ring
lemma sum_prod_circuit_factor (h) : ∑ θ, ∏ b, circuit_height_data S b (branch_coefficient_matrix (.inr h)) θ (y b) (σ b) t =
    (∏ b, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 (σ b))) * S.G h (four_branch_family y t) := by
  rw [← sum_prod_constraint_factors, ← sum_state_eval_reindex (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, branched_height_data_1 S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, circuit_height_data S b (branch_coefficient_matrix (.inr h)) θ (y b) (σ b) t = algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval (some h) Fin.castSucc) θ) *
      algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 (σ b)) * branched_height_data_1 S h b (reindex_coefficients Fin.castSucc θ) (y b) t := by
    intro b; rw [circuit_height_data, extension_apply_of_injective assignment_pair_apply]; rfl
  have blo_104 : (algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval (some h) Fin.castSucc) θ) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval (some h) Fin.castSucc) θ) * algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval (some h) Fin.castSucc) θ) := by
    rw [indicator_mul_indicator, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [blo_104]
  ring

lemma elimination_term_eq (m) : ∑ θ, ∑ σ, ∏ b, circuit_height_data S b (branch_coefficient_matrix m) θ (y b) σ t =
    m.elim (hat S.P · (four_branch_family y t)) (S.G · (four_branch_family y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : HomogeneousMonomialCircuit x w → F, ∑ θ, ∏ b, circuit_height_data S b (branch_coefficient_matrix (.inl c)) θ (y b) σ₀ t = algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition (paired_coordinate_value_1 c) σ₀) *
        ∑ θ, ∏ b, branched_differential_height_data S c b θ (y b) (fun q => σ₀ (relation_shift_1 c q)) (fun q => σ₀ (monomial_circuit_of_branch c q)) t := fun σ₀ => by
      rw [sum_prod_circuit_shift S y (fun _ => σ₀) t c, Fintype.prod_bool, indicator_mul_indicator, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_assignments_eq_double_sum c fun f t₁ => ∑ θ, ∏ b, branched_differential_height_data S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← sum_prod_branch_factors]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : HomogeneousMonomialCircuit x w → F, ∑ θ, ∏ b, circuit_height_data S b (branch_coefficient_matrix (.inr h)) θ (y b) σ₀ t =
        algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition 0 σ₀) * S.G h (four_branch_family y t) := fun σ₀ => by
      rw [sum_prod_circuit_factor S y (fun _ => σ₀) t h, Fintype.prod_bool, indicator_mul_indicator, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, zero_circuit_indicator_mul, Sum.elim_inr]

abbrev branch_flag (x w : ℕ) (h : Bool) : Bool × (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) ⊕ Bool × BranchedFiberData x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma circuit_assignment_cut (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeight_1 (branch_flag x w h) 0 fun Y => ∏ b, algebraic_independent_of_adjoin_eq_top (circuit_assignment_condition m fun q => Y (.inl (b, .inr q))) := by
  refine (CutOutInWeight_1.witt_filtration_finset_prod (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine CutOutInWeight_1.congr ((CutOutInWeight_1.witt_filtration_finset_prod (b := fun _ => 0) fun q : HomogeneousMonomialCircuit x w =>
    CutOutInWeight_1.exists_column_choice_for_det_product (T := fun Y => algebraic_independent_of_adjoin_eq_top (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (branch_flag x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [prod_indicator_eq_indicator_forall]; rfl

lemma shifted_relation_parametrization (h : Bool) (c : Fin (x + 1)) : CutOutInWeight_1 (branch_flag x w h) ((x + 1 - exists_multiple_of_eigenvalue_mem c h) * w + w) fun Y =>
    ∑ θ, ∏ b, branched_differential_height_data S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (relation_shift_1 c q))))
      (fun q => Y (.inl (b, .inr (monomial_circuit_of_branch c q)))) fun q => Y (.inr q) := by
  refine (cut_out_sum (b := (↑x + 1 - ↑↑(exists_multiple_of_eigenvalue_mem c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := cut_out_in_weight_zero (sd := branch_flag x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (relation_shift_1 c q)))
    (fun q => .inl (true, .inr (monomial_circuit_of_branch c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : BranchedFiberData c w → F =>
      (weight_reindex_bilinear (sd := branch_flag x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (monomial_circuit_of_branch c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (cut_out_in_weight_zero (sd := branch_flag x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (relation_shift_1 c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : BranchedFiberData (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine CutOutInWeight_1.congr (((cut_out_sum A).mul B).mono ?_) fun Y => ?_
    · simp only [exists_multiple_of_eigenvalue_mem, Bool.cond_false, BranchedFiberData, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, branched_differential_height_data, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : BranchedFiberData (x + 1 - c) w → F =>
      (weight_reindex_bilinear (sd := branch_flag x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (relation_shift_1 c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (cut_out_in_weight_zero (sd := branch_flag x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (monomial_circuit_of_branch c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : BranchedFiberData c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine CutOutInWeight_1.congr (((cut_out_sum A).mul B).mono ?_) fun Y => ?_
    · simp only [exists_multiple_of_eigenvalue_mem, Bool.cond_true, BranchedFiberData, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, branched_differential_height_data, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma combined_constraint_parametrization (h : Bool) (G : (Fin 4 → BranchedFiberData x w → F) → DifferentialHeightData) : CutOutInWeight_1 (branch_flag x w h) (x * w) fun Y =>
    G (four_branch_family (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (CutOutInWeight_1.congr (cut_out_diagonal (T := fun u Y => G (four_branch_family (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : BranchedFiberData x w => .inr (h, q)) true (by simp [branch_flag])
      fun u => CutOutInWeight_1.exists_column_choice_for_det_product false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [BranchedFiberData])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × BranchedFiberData x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [branch_flag, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma circuit_factor_parametrization [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → BranchedFiberData x w → F} {σ : (ι → F) → HomogeneousMonomialCircuit x w → F}
    {t : (ι → F) → Bool × BranchedFiberData x w → F} (hu : ∀ k, depends_on_one_coordinate (u · k)) (hθ : ∀ k, depends_on_one_coordinate (θ · k)) (hy : ∀ k, depends_on_one_coordinate (y · k))
    (hσ : ∀ k, depends_on_one_coordinate (σ · k)) (ht : ∀ k, depends_on_one_coordinate (t · k)) :
    PlaneCurveParametrizationData D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => circuit_height_data S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((differential_indicator_weight_bound (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (PlaneCurveParametrizationData.line_estimate_of_local_max (joint_weight_filtration_forall fun q : HomogeneousMonomialCircuit x w => joint_weight_filtration_ternary (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (polar_state_weight_bound (s := (x + 4) * s) (polar_state_value := branch_coefficient_matrix) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact branch_factor_parametrization S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact parametrization_of_coordinate_bounds S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := card_monomial_circuit_le_1 (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × BranchedFiberData c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma selector_weight_le_one (c : Fin (x + 1)) (h : Bool) : wt (fun c' => paired_coordinate_value_1 c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, paired_coordinate_value_1, indicator_eq_one_iff] at ha hb
  exact ha.symm.trans hb

private lemma branch_factor_true {c θ y f₁ t₁ t} :
    branched_differential_height_data S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma constraint_factor_true {h z y t} : branched_height_data_1 S h true z y t = algebraic_independent_of_adjoin_eq_top (z = y) := (rfl)
private lemma circuit_true_independent_of_tail {u θ y σ t t'} : circuit_height_data S true u θ y σ t = circuit_height_data S true u θ y σ t' := by
  simp only [circuit_height_data, branch_factor_true, constraint_factor_true]

include S in
theorem uniform_support_bound_1 (hs : w ≤ s) : monomial_parameter_condition_2 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, PlaneCurveParametrizationData D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) ⊕ Bool × BranchedFiberData x w → F =>
      circuit_height_data S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => circuit_factor_parametrization S hs b (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine ⟨fun b v => circuit_height_data S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => circuit_true_independent_of_tail S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change circuit_height_data S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨blo_104, hD, local_congruence_of_intertwining, hmo⟩ := exists_assignment_pair S hA
    refine ⟨fun j k hj => blo_104 (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases local_congruence_of_intertwining with c | h <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective hmo
    · exact ⟨selector_weight_le_one c, by rw [log_deriv_empty_state]; omega, by rw [weight_state_eval none (fun _ _ _ => rfl), log_deriv_empty_state]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [log_deriv_state_eval_some], by rw [weight_state_eval (some h) (Fin.castSucc_injective x), log_deriv_state_eval_some]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (four_branch_family y t 0 = four_branch_family y t 2 ∧ four_branch_family y t 1 = four_branch_family y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (IndicatorDecomposition D i p _) (funext fun st => ?_)).mpr (S.exi_200 (four_branch_family y t))
    calc _ = ∑ a, ∑ m, algebraic_independent_of_adjoin_eq_top (assignment_compatible a st) * ∑ θ, ∑ σ, ∏ b, circuit_height_data S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          algebraic_independent_of_adjoin_eq_top (assignment_compatible (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, circuit_height_data S b u θ (y b) σ t :=
          (sum_pi_sum_type_mul fun u => algebraic_independent_of_adjoin_eq_top (assignment_compatible (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, circuit_height_data S b u θ (y b) σ t).symm
      _ = ∑ local_congruence_of_intertwining, algebraic_independent_of_adjoin_eq_top (assignment_compatible (fun j => branch_coefficient_matrix local_congruence_of_intertwining (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, circuit_height_data S b (branch_coefficient_matrix local_congruence_of_intertwining) θ (y b) σ t :=
          sum_eq_sum_polar_state assignment_pair_apply fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, local_congruence_of_intertwining, hmo⟩ := exists_assignment_pair S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨local_congruence_of_intertwining, hmo⟩
      _ = ∑ c, algebraic_independent_of_adjoin_eq_top (none = st) * hat S.P c (four_branch_family y t) + ∑ h, algebraic_independent_of_adjoin_eq_top (some h = st) * S.G h (four_branch_family y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [elimination_term_eq]
            exact congrArg (· * _) (indicator_congr (state_eval_compatible_iff (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [elimination_term_eq]
            exact congrArg (· * _) (indicator_congr (state_eval_compatible_iff (t := some h) (e := Fin.castSucc)))
      _ = _ := assignment_indicator_factorization st _ _
  · by_cases hu : ∃ local_congruence_of_intertwining, Sum.elim a m = branch_coefficient_matrix local_congruence_of_intertwining
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective hmo
      · refine CutOutInWeight_1.congr (((circuit_assignment_cut h (paired_coordinate_value_1 c)).mul (shifted_relation_parametrization S h c)).mono ?_) fun Y =>
          sum_prod_circuit_shift S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if paired_coordinate_value_1 c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (exists_multiple_of_eigenvalue_mem c h : ℕ) * w := by
          simp only [paired_coordinate_value_1, indicator_eq_one_iff]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine CutOutInWeight_1.congr (((circuit_assignment_cut h 0).mul (combined_constraint_parametrization h (S.G h'))).mono ?_) fun Y =>
          sum_prod_circuit_factor S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine CutOutInWeight_1.congr CutOutInWeight_1.exists_bounded_local_ideal_expansion fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra eva_108
      exact hu (exists_assignment_pair S eva_108).2.2

end
end Ari_102.PolynomialEliminationData.finite_window
