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
lemma modular_coordinate_embedding [Val] (e : R ↪ N) : (modular_coordinate_value (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [modular_coordinate_value, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [modular_coordinate_value] using congrFun h (.inr i)
lemma modular_coordinate_depends_on_one_coordinate [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    depends_on_one_coordinate fun z : ι → F => modular_coordinate_value e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact depends_on_one_coordinate_extend e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def differential_elimination_bound (e : R ↪ N) (z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) :
    (Q ⊕ B) × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ N ⊕ X) ⊕ (Q × MatrixParameterBounds ⊕ B × SiegelAnalyticHypotheses) × differential_family_bound → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (lifting_relation_term q t)) (modular_coordinate_value e fun i => z (relation_term_family q i)) p.2)
      fun b => Sum.elim (fun t => z (parameter_family b t)) (modular_coordinate_value e fun i => z (relation_term_of_sum_index b i)) p.2)
    fun p => p.1.elim (fun q => z (parameter_relation_term q.1 (q.2, p.2))) fun b => z (analytic_family_relation b.1 (b.2, p.2))
lemma differential_elimination_formula [Val] (e : R ↪ N) (k) : depends_on_one_coordinate fun z : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F => differential_elimination_bound e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨lifting_relation_term q (.inl true)⟩
    exact modular_coordinate_depends_on_one_coordinate e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨parameter_family b (.inl true)⟩
    exact modular_coordinate_depends_on_one_coordinate e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype PrimeAdicLiftingHypotheses] [Fintype MatrixParameterBounds] [Fintype SiegelAnalyticHypotheses] [Fintype differential_family_bound]

def product_differential_height {MatrixParameterBounds : Type} [Fintype MatrixParameterBounds] (E : (differential_family_bound → F) → DifferentialHeightData) (w : MatrixParameterBounds × differential_family_bound → F) : DifferentialHeightData := ∏ j, E fun i => w (j, i)

lemma lifting_relation_bound (e : R ↪ N) (E : (differential_family_bound → F) → DifferentialHeightData) (z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) :
    both indexed_differential_height_data (indexed_height_data E) (fun g => differential_elimination_bound e (z g)) =
      algebraic_independent_of_adjoin_eq_top (labeled_family_agreement (pow_100 lifting_relation_term z) (pow_100 parameter_family z) (fun j => modular_coordinate_value e (pow_100 relation_term_family z j)) fun j => modular_coordinate_value e (pow_100 relation_term_of_sum_index z j)) *
        ((∏ j, product_differential_height E (pow_100 parameter_relation_term z j)) * ∏ j, product_differential_height E (pow_100 analytic_family_relation z j)) := by
  unfold both indexed_differential_height_data indexed_height_data
  rw [field_realization_eq_coordinates]
  congr 1
  · apply indicator_congr
    rw [tagged_family_compatible_iff_blocks (ι := Unit) (fun _ => (Equiv.prodSumDistrib (modular_matrix_space T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold labeled_family_agreement
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [product_differential_height, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def relation_height_data (cd : ℕ → PrimeAdicLiftingHypotheses → F) (scaled_pair_sum : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ MatrixParameterBounds × differential_family_bound → F) → DifferentialHeightData)
    (R₁ : ((R ⊕ X) ⊕ SiegelAnalyticHypotheses × differential_family_bound → F) → DifferentialHeightData) (z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (fun r => pow_100 relation_term_family z q (.inl r)) j ≤ σ) *
    operator_family_lipschitz_bound cd R₀ R₁ (fun q => ¬ Num_100 σ₁ scaled_pair_sum fun r => pow_100 relation_term_family z q (.inl r)) (pow_100 relation_term_family z) (pow_100 lifting_relation_term z) (pow_100 parameter_family z) (pow_100 relation_term_of_sum_index z)
      (pow_100 parameter_relation_term z) (pow_100 analytic_family_relation z)

variable {cd : ℕ → PrimeAdicLiftingHypotheses → F} {scaled_pair_sum : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ MatrixParameterBounds × differential_family_bound → F) → DifferentialHeightData}
  {R₁ : ((R ⊕ X) ⊕ SiegelAnalyticHypotheses × differential_family_bound → F) → DifferentialHeightData}

lemma admissible_relation_height (h₀ : ∀ x, is_admissible_scalar (R₀ x)) (h₁ : ∀ x, is_admissible_scalar (R₁ x)) (z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) :
    is_admissible_scalar (relation_height_data cd scaled_pair_sum σ σ₁ R₀ R₁ z) := by
  unfold relation_height_data operator_family_lipschitz_bound specialized_height_data specialize_height_data
  refine is_admissible_scalar.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) (is_admissible_scalar.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) (is_admissible_scalar.mul (is_admissible_scalar.witt_filtration_finset_prod fun j => ?_) (is_admissible_scalar.witt_filtration_finset_prod fun j => ?_)))
  · exact is_admissible_scalar.mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) (is_admissible_scalar.computable_ite (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) (h₀ _))
  · exact is_admissible_scalar.computable_ite (h₁ _) (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)

lemma sum_split_function {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_fun_sum_equiv]
  exact sum_function_uncurry (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : modular_matrix_space T × Q → R → F) (c : modular_matrix_space T × Q → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : modular_matrix_space T × B → Bool ⊕ PrimeAdicLiftingHypotheses → F)
    (y : modular_matrix_space T × B → R ⊕ X → F) (w : modular_matrix_space T × Q → MatrixParameterBounds × differential_family_bound → F) (w' : modular_matrix_space T × B → SiegelAnalyticHypotheses × differential_family_bound → F) :
    modular_matrix_space T → WittAuxiliaryPolynomial Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_differential_height_data (Φ : (modular_matrix_space T → WittAuxiliaryPolynomial Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) → DifferentialHeightData) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [sum_split_function]; refine sum_congr rfl fun κ _ => ?_
  rw [sum_split_function]; refine sum_congr rfl fun c _ => ?_
  rw [sum_split_function]; refine sum_congr rfl fun c' _ => ?_
  rw [sum_split_function]; refine sum_congr rfl fun y _ => ?_
  rw [sum_split_function]; refine sum_congr rfl fun w _ => ?_
  exact sum_function_uncurry _

theorem differential_bound_of_injective (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (modular_matrix_space T × B))
    (hcd : ∀ a < card (modular_matrix_space T × B), ∀ b < card (modular_matrix_space T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (differential_family_bound → F) → DifferentialHeightData} (hE : E 0 = 1) {V : (R → F) → (X → F) → DifferentialHeightData}
    (h₀ : ∀ κ, Num_100 σ₁ scaled_pair_sum κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * product_differential_height E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * product_differential_height E w) (x : modular_matrix_space T → Q × X → F) :
    ∑ u : modular_matrix_space T → WittAuxiliaryPolynomial Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F, relation_height_data cd scaled_pair_sum σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both indexed_differential_height_data (indexed_height_data E) (fun g => differential_elimination_bound e (Sum.elim (x g) (u g))) =
      ∑ κ : modular_matrix_space T × Q → R → F, algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], product_differential_height (differential_family_bound := differential_family_bound) (MatrixParameterBounds := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_differential_height_data]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : modular_matrix_space T × Q → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : modular_matrix_space T × B → Bool ⊕ PrimeAdicLiftingHypotheses → F) (y : modular_matrix_space T × B → R ⊕ X → F)
      (w : modular_matrix_space T × Q → MatrixParameterBounds × differential_family_bound → F) (w' : modular_matrix_space T × B → SiegelAnalyticHypotheses × differential_family_bound → F), pow_100 relation_term_family (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) * ∑ c, ∑ c' : modular_matrix_space T × B → Bool ⊕ PrimeAdicLiftingHypotheses → F, ∑ y, ∑ w, ∑ w',
    operator_family_lipschitz_bound cd R₀ R₁ (fun q => ¬ Num_100 σ₁ scaled_pair_sum (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (algebraic_independent_of_adjoin_eq_top (labeled_family_agreement c c' (fun j => modular_coordinate_value e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => modular_coordinate_value e (y j)) *
        ((∏ j, product_differential_height E (w j)) * ∏ j, product_differential_height E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [lifting_relation_bound, relation_height_data, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ
    · rw [height_data_product (card_bad_windows_le hl hσ hB) hcd R₀ R₁ (hw MatrixParameterBounds) (hw SiegelAnalyticHypotheses) (modular_coordinate_embedding e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [indicator_eq_zero_of_not hB, zero_mul]

theorem adic_lifting_card_bound {w x s₀ s₁ : ℕ} (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : PrimeAdicLiftingHypotheses ≃ Fin w)
    (h₀ : differential_data_joint_weight_filtration s₀ R₀) (h₁ : differential_data_joint_weight_filtration s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    differential_height_functional_condition (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (MatrixParameterBounds × differential_family_bound) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (SiegelAnalyticHypotheses × differential_family_bound)))))) (x * T ^ 2)
      (relation_height_data (T := T) (Q := Q) (B := B) (exists_bounded_projection_code e) scaled_pair_sum σ σ₁ R₀ R₁) := by
  subst hw
  have valuation_det_le_of_span : card (modular_matrix_space T) = 2 ^ T := by simp
  have h_le_1872 : card PrimeAdicLiftingHypotheses = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have h_loc_7348 : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), depends_on_one_coordinate fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := differential_height_family_condition.reindex_bounded_family (I := Unit) (prescribed_valuation_exponents (σ := σ) hl hR (κ := fun (v : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F) q r => v (relation_term_family q (.inl r)))
    fun q r => lit _)
  have hc : differential_height_functional_condition (x * T ^ 4) (x * T ^ 2) fun z : modular_matrix_space T → RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F =>
      algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility (exists_bounded_projection_code e) (pow_100 lifting_relation_term z) (pow_100 parameter_family z)) := by
    refine (differential_height_family_condition.finite_family_of_curried_bounds (I := Unit) (κ := Q × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ B × (Bool ⊕ PrimeAdicLiftingHypotheses)) hT
      (f := fun _ y => algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility (exists_bounded_projection_code e) (fun (j : modular_matrix_space T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : modular_matrix_space T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).exists_polynomial_lift_with_support (Sum.elim (fun p => lifting_relation_term p.1 p.2) fun p => parameter_family p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @joint_weight_filtration.mono Val.aeval_zero_of_universal_vanishing _ _ _ _ _ (@joint_weight_filtration_one Val.aeval_zero_of_universal_vanishing _ _) le_rfl fun y =>
          (indicator_eq_one_of_true ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (modular_matrix_space T × (Q × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ B × (Bool ⊕ PrimeAdicLiftingHypotheses))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @growth_le_of_power_bound Val.aeval_zero_of_universal_vanishing _ _ _ _ (@finite_family_specialization_bound Val.aeval_zero_of_universal_vanishing _ (modular_matrix_space T × Q) (modular_matrix_space T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, valuation_det_le_of_span, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, valuation_det_le_of_span, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, valuation_det_le_of_span]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, h_le_1872]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, joint_weight_filtration (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (MatrixParameterBounds × differential_family_bound) + 10 * s₀))
      fun v : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F => algebraic_independent_of_adjoin_eq_top (v (lifting_relation_term q (.inl true)) = 1 ↔ ¬ Num_100 σ₁ scaled_pair_sum fun r => v (relation_term_family q (.inl r))) *
        specialized_height_data R₀ (v (lifting_relation_term q (.inl true))) (fun i => v (relation_term_family q i)) fun i => v (parameter_relation_term q i) := by
    intro q
    have : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨lifting_relation_term q (.inl true)⟩
    have h_loc_14595 : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact joint_weight_filtration.mul (joint_weight_filtration_bound_1 (σ := σ₁) hl h_loc_14595 (κ := fun v r => v (relation_term_family q (.inl r))) (fun r => lit _) (lit (lifting_relation_term q (.inl true))))
      (specialized_height_bound h₀ (lit (lifting_relation_term q (.inl true))) (fun i => lit (relation_term_family q i)) fun i => lit (parameter_relation_term q i))
  have hbq : ∀ b : B, joint_weight_filtration (10 * s₁ + 10 * (card (R ⊕ X) + card (SiegelAnalyticHypotheses × differential_family_bound)))
      fun v : RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound → F => specialize_height_data R₁ (v (parameter_family b (.inl true))) (fun i => v (relation_term_of_sum_index b i)) fun i => v (analytic_family_relation b i) := by
    intro b
    have : Nonempty (RelationTerm Q B R X PrimeAdicLiftingHypotheses MatrixParameterBounds SiegelAnalyticHypotheses differential_family_bound) := ⟨parameter_family b (.inl true)⟩
    exact specialize_height_bound h₁ (lit (parameter_family b (.inl true))) (fun i => lit (relation_term_of_sum_index b i)) fun i => lit (analytic_family_relation b i)
  have hf := differential_height_family_condition.exists_column_choice_for_det_product (I := Unit) (T := T) (joint_weight_filtration.mul (joint_weight_filtration_prod hq) (joint_weight_filtration_prod hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [relation_height_data, operator_family_lipschitz_bound, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end FiniteElimination

end
end Ari_102.PolynomialEliminationData
