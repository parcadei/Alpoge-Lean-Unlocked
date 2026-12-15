import P.ProjectiveImageCriterion_M51939
import P.IndexedClassPresentation_M68899

noncomputable section

namespace w_arith.EffectiveForm_1.is_dedekind_order

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open ValuedFieldExtensions_5.Data_1.AdmissibleScale (IndexedClassPresentation)
open scoped Classical

abbrev complex_function_condition_2 (S : ValuativeRankOneBounds) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev valuative_coordinate_space (S : ValuativeRankOneBounds) : Type := Fin S.g ⊕ complex_function_condition_2 S 2 ⊕ complex_function_condition_2 S S.n₀ ⊕ complex_function_condition_2 S S.n₀ ⊕ complex_function_condition_2 S S.n₁ ⊕
  complex_function_condition_2 S (2 * S.n₀ + S.n₁ - 1) ⊕ complex_function_condition_2 S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev PairedCoordinateIndices (S : ValuativeRankOneBounds) : Type := valuative_coordinate_space S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def extract_weighted_indices (S : ValuativeRankOneBounds) : FiniteScaleParameters (PairedCoordinateIndices S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : ValuativeRankOneBounds}

def exists_geometric_bound_of_generators {k : Type} (z : FiniteScaleParameters k S) : PairedCoordinateIndices S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.coordinate_values <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem map_weighted_indices_eq_parameters {k : Type} (z : FiniteScaleParameters k S) : (extract_weighted_indices S).map (exists_geometric_bound_of_generators z) = z := rfl

theorem map_inr_coordinates_eq_parameters {k W : Type} (y : W ⊕ PairedCoordinateIndices S → k) (z : FiniteScaleParameters k S) (h : y ∘ Sum.inr = exists_geometric_bound_of_generators z) :
    ((extract_weighted_indices S).map Sum.inr).map y = z := by
  rw [← map_weighted_indices_eq_parameters z, ← h]
  rfl

theorem generator_bound_map_comp {k k' : Type} (z : FiniteScaleParameters k S) (φ : k → k') : exists_geometric_bound_of_generators (z.map φ) = φ ∘ exists_geometric_bound_of_generators z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem coeff_mem_of_mem_span {k : Type} {z : FiniteScaleParameters k S} {T : Set k} (h : z.point_lies_in_open T) (i : PairedCoordinateIndices S) : exists_geometric_bound_of_generators z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(h_loc_9582 _).1, (h_loc_9582 _).2.1 _ _, ((h_loc_9582 _).2.2.1 _ _).1, ((h_loc_9582 _).2.2.1 _ _).2, (h_loc_9582 _).2.2.2.1 _ _,
    (h_loc_9582 _).2.2.2.2.1 _ _, (h_loc_9582 _).2.2.2.2.2.1 _ _, (h_loc_9582 _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, abv_100 _ _,
    h7 _ _]

abbrev IndependentTriple (S : ValuativeRankOneBounds) (n : ℕ) : Type := IndexedClassPresentation S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : IndependentTriple S n → k)

def homogeneous_system_of_integral_extension : Fin S.s → k := fun j => c (.inr (.inl j))

def coordinate_coefficient_matrix : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def homogeneous_relations_change_basis (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ homogeneous_elimination_estimate S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def exists_limit_polynomial_system (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → Place_1 k K) : ApproximateRootTranslations k K S :=
  ⟨X, homogeneous_system_of_integral_extension c, coordinate_coefficient_matrix c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, homogeneous_relations_change_basis c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : PairedCoordinateIndices S → k) : Prop := ∃ f Q, (exists_limit_polynomial_system c X e f Q).PolynomialBranchConditions ∧ t = exists_geometric_bound_of_generators (exists_limit_polynomial_system c X e f Q).exists_exponential_counting_parameters

def power_series_evaluation_condition (t : PairedCoordinateIndices S → k) (z : Fin 2 → K) : Prop := ProjectiveImageCriterion (fun i => c (.inl i)) z ∧
  ∃ X e, FunctionFieldFrameBounds S.g S.n₀ S.n₁ S.L S.L z X (homogeneous_system_of_integral_extension c) e ∧ Core c X e t

def filtration_polynomial_data (f : branch_index_type S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ homogeneous_elimination_estimate S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem core_filtration_eq : Core c X (filtration_polynomial_data fun j => e j.1 j.2) = Core c X e := by
  have : exists_limit_polynomial_system c X (filtration_polynomial_data fun j => e j.1 j.2) = exists_limit_polynomial_system c X e := by
    funext f Q
    unfold exists_limit_polynomial_system
    congr 1
    funext ν w i
    by_cases h : w ∈ homogeneous_elimination_estimate S.n₀ S.n₁ <;> simp [homogeneous_relations_change_basis, filtration_polynomial_data, h]
  unfold Core
  rw [this]

end

def Bou_100 {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : IndependentTriple S n ⊕ PairedCoordinateIndices S → ℂ) : Prop :=
  polynomial_direction_condition p (homogeneous_system_of_integral_extension (y ∘ .inl)) (coordinate_coefficient_matrix (y ∘ .inl)) ∧ ∃ C : ComplexFieldWithCoordinates, C.PolynomialGrowthFiltration (2 * n) ∧ power_series_evaluation_condition (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [Pol_100 P] {S : P → ValuativeRankOneBounds}

structure ParameterFamilyControl (S : P → ValuativeRankOneBounds) : Prop where
  g : SublatticeShiftAndTailConditions fun π => (S π).g
  n₀ : SublatticeShiftAndTailConditions fun π => (S π).n₀
  n₁ : SublatticeShiftAndTailConditions fun π => (S π).n₁
  m : SublatticeShiftAndTailConditions fun π => (S π).m
  s : SublatticeShiftAndTailConditions fun π => (S π).s
  r : SublatticeShiftAndTailConditions fun π => (S π).r
  M : SublatticeShiftAndTailConditions fun π => (S π).M
  M' : SublatticeShiftAndTailConditions fun π => (S π).M'
  M₁ : SublatticeShiftAndTailConditions fun π => (S π).M₁
  L : SublatticeShiftAndTailConditions fun π => (S π).L
  L' : SublatticeShiftAndTailConditions fun π => (S π).L'
  L₁ : SublatticeShiftAndTailConditions fun π => (S π).L₁

theorem rank_bound_size_eq_sum (S : ValuativeRankOneBounds) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem commuting_nilpotent_derivation_reduction (h : SublatticeShiftAndTailConditions S) : ParameterFamilyControl S := by
  constructor <;> exact h.bounded_sum_of_size_le_1 fun π => by rw [rank_bound_size_eq_sum, expression_bound_nat_cast]; omega

theorem bounded_sum_dim {g w : P → ℕ} (hg : SublatticeShiftAndTailConditions g) (hw : SublatticeShiftAndTailConditions w) : SublatticeShiftAndTailConditions fun π => dim (g π) (w π) := by
  unfold ValuedFieldExtensions_5.dim
  fun_prop

theorem bounded_sum_of_elimination {a b w : P → ℕ} (ha : SublatticeShiftAndTailConditions a) (hb : SublatticeShiftAndTailConditions b) (hw : ∀ π, w π ∈ homogeneous_elimination_estimate (a π) (b π)) : SublatticeShiftAndTailConditions w :=
  SublatticeShiftAndTailConditions.hei_100 (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [homogeneous_elimination_estimate, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem subgroup_growth_of_elimination (a b : P → ℕ) : subgroup_growth_condition fun π => homogeneous_elimination_estimate (a π) (b π) :=
  ⟨fun _ => inferInstance, (SublatticeShiftAndTailConditions.const 5).hei_100 fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem paired_indices_growth (h : SublatticeShiftAndTailConditions S) : subgroup_growth_condition fun π => PairedCoordinateIndices (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := commuting_nilpotent_derivation_reduction h
  have e {w : P → ℕ} (hw : SublatticeShiftAndTailConditions w) : subgroup_growth_condition fun π => complex_function_condition_2 (S π) (w π) :=
    (subgroup_growth_condition.fin g).witt_filtration_finset_prod ((subgroup_growth_condition.fin (bounded_sum_dim g hw)).witt_filtration_finset_prod (.fin M))
  exact ((subgroup_growth_condition.fin g).pol_100 <| (e (.const 2)).pol_100 <| (e n₀).pol_100 <| (e n₀).pol_100 <| (e n₁).pol_100 <| (e (by fun_prop)).pol_100 <|
    (e (by fun_prop)).pol_100 ((subgroup_growth_condition.fin g).witt_filtration_finset_prod ((subgroup_growth_condition.fin r).witt_filtration_finset_prod (.fin (bounded_sum_dim g (.const 2)))))).pol_100 <|
    (subgroup_growth_condition.fin s).pol_100 <| ((subgroup_growth_condition.fin r).witt_filtration_finset_prod (.fin s)).pol_100 <| (subgroup_growth_condition.fin M).pol_100 <| (subgroup_growth_condition.fin M').pol_100 <| (subgroup_growth_condition.fin M₁).pol_100 <|
    ((subgroup_growth_condition.fin (bounded_sum_dim g m)).witt_filtration_finset_prod (.fin M')).pol_100 ((subgroup_growth_condition.fin g).witt_filtration_finset_prod (.fin M₁))

theorem subgroup_growth_of_bounded_sum (h : SublatticeShiftAndTailConditions S) {n : P → ℕ} (hn : SublatticeShiftAndTailConditions n) : subgroup_growth_condition fun π => IndependentTriple (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := commuting_nilpotent_derivation_reduction h
  have f1 : subgroup_growth_condition fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : subgroup_growth_condition fun p : Σ π, Fin (S π).g × homogeneous_elimination_estimate (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (bounded_sum_dim (g.comp (.finsum_sigma_of_finite_support .id')) (bounded_sum_of_elimination (n₀.comp (.finsum_sigma_of_finite_support .id')) (n₁.comp (.finsum_sigma_of_finite_support .id')) fun p => p.2.2.2))
  exact (f1.witt_filtration_finset_prod f1).pol_100 <| (subgroup_growth_condition.fin s).pol_100 <| ((subgroup_growth_condition.fin r).witt_filtration_finset_prod (.fin s)).pol_100 <| (subgroup_growth_condition.fin g).pol_100 <|
    ((subgroup_growth_condition.fin g).witt_filtration_finset_prod (subgroup_growth_of_elimination _ _)).finsum_sigma_of_finite_support (f2.witt_filtration_finset_prod f2)

end

end w_arith.EffectiveForm_1.is_dedekind_order
