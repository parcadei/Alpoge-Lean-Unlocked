module

public import P.EquivariantFiltrationFamily_M54787

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteElimination
open dedekind_bound_1

section vars
variable (Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound : Type)
abbrev WittAuxiliaryPolynomial := Q × R ⊕ Q × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ B × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ B × (R ⊕ X) ⊕ Q × MatrixParameterBounds × differential_family_bound ⊕ B × SiegelAnalyticHypotheses × differential_family_bound
abbrev RelationTerm := Q × X ⊕ WittAuxiliaryPolynomial Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound
variable {Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound}
def relation_term_family (q : Q) : R ⊕ X → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def lifting_relation_term (q : Q) (t : Bool ⊕ PrimeAdicLiftingHypotheses) : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound := .inr (.inr (.inl (q, t)))
def parameter_family (b : B) (t : Bool ⊕ PrimeAdicLiftingHypotheses) : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound := .inr (.inr (.inr (.inl (b, t))))
def relation_term_of_sum_index (b : B) (i : R ⊕ X) : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound := .inr (.inr (.inr (.inr (.inl (b, i)))))
def parameter_relation_term (q : Q) (i : MatrixParameterBounds × differential_family_bound) : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def analytic_family_relation (b : B) (i : SiegelAnalyticHypotheses × differential_family_bound) : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def pow_100 {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : modular_matrix_space T → ι → F) (j : modular_matrix_space T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound N : Type} {T : ℕ}

def modular_coordinate_value (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma modular_coordinate_embedding [Val] (e : R ↪ N) : (modular_coordinate_value (X := X) e).Injective := fun p p' h => by
  have h1 := (ext_derivation_quotient e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma modular_coordinate_depends_on_one_coordinate [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    depends_on_one_coordinate fun z : ι → F => modular_coordinate_value e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact depends_on_one_coordinate_extend e (fun r => v (.inl r)) n
  | inr i => exact depends_on_one_coordinate.exists_complex_lattice_realization _

def differential_elimination_bound (e : R ↪ N) (z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) :
    (Q ⊕ B) × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ N ⊕ X) ⊕ (Q × MatrixParameterBounds ⊕ B × SiegelAnalyticHypotheses) × differential_family_bound → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (lifting_relation_term q t)) (modular_coordinate_value e fun i => z (relation_term_family q i)) p.2)
      fun b => Sum.elim (fun t => z (parameter_family b t)) (modular_coordinate_value e fun i => z (relation_term_of_sum_index b i)) p.2)
    fun p => p.1.elim (fun q => z (parameter_relation_term q.1 (q.2, p.2))) fun b => z (analytic_family_relation b.1 (b.2, p.2))
lemma differential_elimination_formula [Val] (e : R ↪ N) (k) : depends_on_one_coordinate fun z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F => differential_elimination_bound e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact depends_on_one_coordinate.exists_complex_lattice_realization _
  · exact haveI : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨lifting_relation_term q (.inl true)⟩; modular_coordinate_depends_on_one_coordinate e (relation_term_family q) n
  · exact depends_on_one_coordinate.exists_complex_lattice_realization _
  · exact haveI : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨parameter_family b (.inl true)⟩; modular_coordinate_depends_on_one_coordinate e (relation_term_of_sum_index b) n
  · exact depends_on_one_coordinate.exists_complex_lattice_realization _
  · exact depends_on_one_coordinate.exists_complex_lattice_realization _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype PrimeAdicLiftingHypotheses] [Fintype MatrixParameterBounds] [Fintype SiegelAnalyticHypotheses] [Fintype differential_family_bound]

def product_differential_height {MatrixParameterBounds : Type} [Fintype MatrixParameterBounds] (E : (differential_family_bound → F) → DifferentialHeightData) (w : MatrixParameterBounds × differential_family_bound → F) : DifferentialHeightData := ∏ j, E fun i => w (j, i)

lemma lifting_relation_bound (e : R ↪ N) (E : (differential_family_bound → F) → DifferentialHeightData) (z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) :
    both indexed_differential_height_data (indexed_height_data E) (fun g => differential_elimination_bound e (z g)) =
      algebraic_independent_of_adjoin_eq_top (labeled_family_agreement (pow_100 lifting_relation_term z) (pow_100 parameter_family z) (fun j => modular_coordinate_value e (pow_100 relation_term_family z j)) fun j => modular_coordinate_value e (pow_100 relation_term_of_sum_index z j)) *
        ((∏ j, product_differential_height E (pow_100 parameter_relation_term z j)) * ∏ j, product_differential_height E (pow_100 analytic_family_relation z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (modular_matrix_space T) Q B).symm
    rw [indexed_differential_height_data, field_realization_eq_coordinates, tagged_family_compatible_iff_blocks (I := fun _ : Unit => modular_matrix_space T × Q ⊕ modular_matrix_space T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, labeled_family_agreement]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [indexed_height_data, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def relation_height_data (cd : ℕ → PrimeAdicLiftingHypotheses → F) (scaled_pair_sum : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ MatrixParameterBounds × differential_family_bound → F) → DifferentialHeightData)
    (R₁ : ((R ⊕ X) ⊕ SiegelAnalyticHypotheses × differential_family_bound → F) → DifferentialHeightData) (z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (fun r => pow_100 relation_term_family z q (.inl r)) j ≤ σ) *
    operator_family_lipschitz_bound cd R₀ R₁ (fun q => ¬ Num_100 σ₁ scaled_pair_sum fun r => pow_100 relation_term_family z q (.inl r)) (pow_100 relation_term_family z) (pow_100 lifting_relation_term z) (pow_100 parameter_family z) (pow_100 relation_term_of_sum_index z)
      (pow_100 parameter_relation_term z) (pow_100 analytic_family_relation z)

variable {cd : ℕ → PrimeAdicLiftingHypotheses → F} {scaled_pair_sum : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ MatrixParameterBounds × differential_family_bound → F) → DifferentialHeightData}
  {R₁ : ((R ⊕ X) ⊕ SiegelAnalyticHypotheses × differential_family_bound → F) → DifferentialHeightData}

lemma admissible_relation_height (h₀ : ∀ x, is_admissible_scalar (R₀ x)) (h₁ : ∀ x, is_admissible_scalar (R₁ x)) (z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) :
    is_admissible_scalar (relation_height_data cd scaled_pair_sum σ σ₁ R₀ R₁ z) :=
  (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.witt_filtration_finset_prod fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).computable_ite (h₀ _))).mul
    (is_admissible_scalar.witt_filtration_finset_prod fun _ => (h₁ _).computable_ite (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))))

lemma sum_split_function {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_fun_sum_equiv, sum_function_uncurry]

theorem differential_bound_of_injective (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (modular_matrix_space T × B))
    (hcd : ∀ a < card (modular_matrix_space T × B), ∀ b < card (modular_matrix_space T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (differential_family_bound → F) → DifferentialHeightData} (hE : E 0 = 1) {V : (R → F) → (X → F) → DifferentialHeightData}
    (h₀ : ∀ κ, Num_100 σ₁ scaled_pair_sum κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * product_differential_height E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * product_differential_height E w) (x : modular_matrix_space T → Q × X → F) :
    ∑ u : modular_matrix_space T → WittAuxiliaryPolynomial Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F, relation_height_data cd scaled_pair_sum σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both indexed_differential_height_data (indexed_height_data E) (fun g => differential_elimination_bound e (Sum.elim (x g) (u g))) =
      ∑ κ : modular_matrix_space T × Q → R → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have wei_121 : ∀ (MatrixParameterBounds : Type) [Fintype MatrixParameterBounds], product_differential_height E (0 : MatrixParameterBounds × differential_family_bound → F) = 1 := fun MatrixParameterBounds _ => prod_eq_one fun _ _ => hE
  simp only [lifting_relation_bound, sum_split_function, sum_function_uncurry (X := modular_matrix_space T) (S := B) (Λ := SiegelAnalyticHypotheses × differential_family_bound)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : modular_matrix_space T → _ → F, pow_100 relation_term_family (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [relation_height_data, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ
  swap
  · simp only [indicator_eq_zero_of_not hκ, zero_mul]
  congr 1
  refine (height_data_product (card_bad_windows_le hl hσ hκ) hcd R₀ R₁ (wei_121 MatrixParameterBounds) (wei_121 SiegelAnalyticHypotheses) (modular_coordinate_embedding e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem adic_lifting_card_bound {w x s₀ s₁ : ℕ} (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : PrimeAdicLiftingHypotheses ≃ Fin w)
    (h₀ : differential_data_joint_weight_filtration s₀ R₀) (h₁ : differential_data_joint_weight_filtration s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    differential_height_functional_condition (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (MatrixParameterBounds × differential_family_bound) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (SiegelAnalyticHypotheses × differential_family_bound)))))) (x * T ^ 2)
      (relation_height_data (T := T) (Q := Q) (B := B) (exists_bounded_projection_code e) scaled_pair_sum σ σ₁ R₀ R₁) := by
  have hw' : card PrimeAdicLiftingHypotheses = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have valuation_det_le_of_span : ∀ (I : Type) [Fintype I], card (modular_matrix_space T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : differential_data_joint_weight_filtration (x * 2 ^ T) fun y : modular_matrix_space T × ((Q ⊕ B) × (Bool ⊕ PrimeAdicLiftingHypotheses)) → F =>
      algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility (exists_bounded_projection_code e) (fun (j : modular_matrix_space T × Q) t => y (j.1, .inl j.2, t))
        fun (j : modular_matrix_space T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.aeval_zero_of_universal_vanishing
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact joint_weight_filtration_congr joint_weight_filtration_one fun y => indicator_eq_one_of_true ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine growth_le_of_power_bound (finite_family_specialization_bound e ?_ ?_ (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) ?_
    · rw [valuation_det_le_of_span, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [valuation_det_le_of_span, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [valuation_det_le_of_span, valuation_det_le_of_span, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (differential_height_family_condition.finite_family_of_curried_bounds (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).exists_polynomial_lift_with_support (κ := RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) fun p => p.1.elim lifting_relation_term parameter_family p.2
  have c2 : joint_weight_filtration (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (MatrixParameterBounds × differential_family_bound) + 10 * s₀)))
      fun z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F => ∏ q, algebraic_independent_of_adjoin_eq_top (z (lifting_relation_term q (.inl true)) = 1 ↔
        ¬ Num_100 σ₁ scaled_pair_sum fun r => z (relation_term_family q (.inl r))) *
        specialized_height_data R₀ (z (lifting_relation_term q (.inl true))) (fun i => z (relation_term_family q i)) fun i => z (parameter_relation_term q i) := joint_weight_filtration_prod fun q => by
    have : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨lifting_relation_term q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (joint_weight_filtration_bound_1 hl (by rw [pow_succ]; omega) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _)).mul
      (specialized_height_bound h₀ (depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
  have curve_point_vanishing_of_fiber_hypotheses : joint_weight_filtration (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (SiegelAnalyticHypotheses × differential_family_bound))))
      fun z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F => ∏ b,
        specialize_height_data R₁ (z (parameter_family b (.inl true))) (fun i => z (relation_term_of_sum_index b i)) fun i => z (analytic_family_relation b i) := joint_weight_filtration_prod fun b => by
    have : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨parameter_family b (.inl true)⟩
    exact specialize_height_bound h₁ (depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine ((differential_height_family_condition.reindex_bounded_family (prescribed_valuation_exponents (σ := σ) hl hR (κ := fun (z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) q r => z (relation_term_family q (.inl r)))
    fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _)).mul (c1.mul (differential_height_family_condition.exists_column_choice_for_det_product (c2.mul curve_point_vanishing_of_fiber_hypotheses)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [relation_height_data, operator_family_lipschitz_bound, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (modular_matrix_space T)))]
  rfl

end FiniteElimination

open dedekind_bound_1 FiniteElimination in
theorem finite_frame_height_condition [Val] {P : IndexedFrame} {k σ₁ nR T OrbitChartFamily x : ℕ} {nhds_within_eq_of_generation_bounds sz : Bool → ℕ} {X differential_family_bound Q R : Type} [Fintype X] [Fintype differential_family_bound]
    [Fintype Q] [Fintype R] {E : (differential_family_bound → F) → DifferentialHeightData} {f : (X → F) → DifferentialHeightData} {scaled_pair_sum : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → DifferentialHeightData} (hV : finite_matrix_family_condition P k f scaled_pair_sum V) (hR : card R ≤ nR)
    (h : ∀ exi_138, ∃ GradedDomain : ((R ⊕ X) ⊕ Fin (nhds_within_eq_of_generation_bounds exi_138) × differential_family_bound → F) → DifferentialHeightData, differential_data_joint_weight_filtration (sz exi_138) GradedDomain ∧ (∀ x, is_admissible_scalar (GradedDomain x)) ∧
      ∀ κ, exi_138 = true ∨ Num_100 σ₁ scaled_pair_sum κ → ∀ x,
        V κ x = ∑ w, GradedDomain (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (OrbitChartFamily * 2 ^ T))
    (h3 : (card Q + OrbitChartFamily + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    FermionicVacuumRelations P.DifferentialGeneratingSystem P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + nhds_within_eq_of_generation_bounds false * card differential_family_bound + nR + (k + 1) * T) +
            OrbitChartFamily * (sz true + nhds_within_eq_of_generation_bounds true * card differential_family_bound + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + nhds_within_eq_of_generation_bounds false * card differential_family_bound + 3 * T) + OrbitChartFamily * (nR + card X + nhds_within_eq_of_generation_bounds true * card differential_family_bound + 3 * T)⟩
      (indexed_height_data (T := T) (J := Q) f) (both (indexed_differential_height_data (J := Q ⊕ Fin OrbitChartFamily) (PrimeAdicLiftingHypotheses := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (indexed_height_data (J := Q × Fin (nhds_within_eq_of_generation_bounds false) ⊕ Fin OrbitChartFamily × Fin (nhds_within_eq_of_generation_bounds true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left OrbitChartFamily hR
  have valuation_det_le_of_span : card (modular_matrix_space T × Fin OrbitChartFamily) = OrbitChartFamily * 2 ^ T := by simp [mul_comm]
  have hW : OrbitChartFamily ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨WittAuxiliaryPolynomial Q (Fin OrbitChartFamily) R X (Fin T ⊕ Fin T) (Fin (nhds_within_eq_of_generation_bounds false)) (Fin (nhds_within_eq_of_generation_bounds true)) differential_family_bound, inferInstance,
    relation_height_data (exists_bounded_projection_code finSumFinEquiv) scaled_pair_sum P.σ σ₁ R₀ R₁, differential_elimination_bound e, ?_,
    (adic_lifting_card_bound hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (admissible_relation_height s₀ s₁ z).exists_uniform_weight_power_bound, (admissible_relation_height s₀ s₁ z).f670928⟩, differential_elimination_formula e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left OrbitChartFamily (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      nhds_within_eq_of_generation_bounds false * card differential_family_bound = u, nhds_within_eq_of_generation_bounds true * card differential_family_bound = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm OrbitChartFamily, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := modular_matrix_space T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : modular_matrix_space T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [indexed_height_data, Fintype.prod_prod_type]
    · rw [differential_bound_of_injective hV.1 (valuation_det_le_of_span ▸ h2) (binary_encoding_inj_on _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [valuation_det_le_of_span, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end Ari_102.PolynomialEliminationData
