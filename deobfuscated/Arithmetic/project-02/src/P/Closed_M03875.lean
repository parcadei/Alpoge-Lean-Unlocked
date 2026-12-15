import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Equiv

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def flat_condition_transpose (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def translation_bound_of_steps (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((translation_bound_of_steps ε (flat_condition_transpose (ε i) v) l).1, i :: (translation_bound_of_steps ε (flat_condition_transpose (ε i) v) l).2) else translation_bound_of_steps ε v l

def exists_extension_matrix_data (g : Order.DirectionalValuationData d) : List (Fin d) := Classical.epsilon fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g

def paired_branch_step (ε : Fin d → Sym2 V) (v : V) (g : Order.DirectionalValuationData d) : V := (translation_bound_of_steps ε v (exists_extension_matrix_data g)).1

def exists_real_invertible_intertwiner (ε : Fin d → Sym2 V) (v : V) (g : Order.DirectionalValuationData d) : Order.DirectionalValuationData d := exists_eventual_affine_exponent (translation_bound_of_steps ε v (exists_extension_matrix_data g)).2

def fg_adjoin_and_is_transcendence_basis (S : Finset (Fin d)) : Subgroup (Order.DirectionalValuationData d) := Subgroup.closure (gen '' S)

def uniform_polynomial_criterion (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.DirectionalValuationData d) : Prop :=
  ∀ n : ℤ, exists_real_invertible_intertwiner ε v g ≠ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n)

def Closed_1 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) = 1

def selected_edge_count (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => paired_branch_step ε v (card_le_of_derivative_lower_bound S) = w)

def PrescribedLocalFactors (φ : MulAut (Order.DirectionalValuationData d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (card_le_of_derivative_lower_bound .univ) = card_le_of_derivative_lower_bound .univ ∧ ∀ v g,
  paired_branch_step ε' v (φ g) = paired_branch_step ε v g ∧ (exists_real_invertible_intertwiner ε' v (φ g) = 1 ↔ exists_real_invertible_intertwiner ε v g = 1) ∧
    ∀ h, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε' v (φ g)) (exists_real_invertible_intertwiner ε' v (φ h)) = exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v g) (exists_real_invertible_intertwiner ε v h)

def preserves_edge_data (φ : MulAut (Order.DirectionalValuationData d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, exists_real_invertible_intertwiner ε v (φ g) = exists_real_invertible_intertwiner ε v g

def bal_100 (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def preserves_valuation_coloring (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.DirectionalValuationData d)) : Prop :=
  ∀ i, φ (gen i) = (card_le_of_derivative_lower_bound (bal_100 col i) ^ m)⁻¹ * gen i * card_le_of_derivative_lower_bound (bal_100 col i) ^ m

def edge_family_condition (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, paired_branch_step ε v (card_le_of_derivative_lower_bound .univ ^ n) = w

def box_parametrization_principle (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def finite_norm_bound_2 : Prop := box_parametrization_principle fun {_ V} _ _ ε => ∀ v,
  (∀ l, paired_branch_step ε v (exists_eventual_affine_exponent l) = (translation_bound_of_steps ε v l).1 ∧ exists_real_invertible_intertwiner ε v (exists_eventual_affine_exponent l) = exists_eventual_affine_exponent (translation_bound_of_steps ε v l).2) ∧
  paired_branch_step ε v 1 = v ∧ exists_real_invertible_intertwiner ε v 1 = 1 ∧
  (∀ i, paired_branch_step ε v (gen i) = flat_condition_transpose (ε i) v ∧ exists_real_invertible_intertwiner ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h ∧ exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h) ∧
    paired_branch_step ε v (exists_real_invertible_intertwiner ε v g) = paired_branch_step ε v g ∧ exists_real_invertible_intertwiner ε v (exists_real_invertible_intertwiner ε v g) = exists_real_invertible_intertwiner ε v g ∧
    (translation_bound_of_steps ε v (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g))).2 = exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g) ∧ paired_branch_step ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ fg_adjoin_and_is_transcendence_basis S → exists_real_invertible_intertwiner ε v g ∈ fg_adjoin_and_is_transcendence_basis S ∧ ∀ i ∈ exists_extension_matrix_data g, i ∈ S

def polynomial_atlas_index_condition : Prop := box_parametrization_principle fun ε => PrescribedLocalFactors 1 ε ε ∧
  (∀ φ ε', PrescribedLocalFactors φ ε ε' → PrescribedLocalFactors φ⁻¹ ε' ε ∧ (∀ ψ ε'', PrescribedLocalFactors ψ ε' ε'' → PrescribedLocalFactors (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, exists_real_invertible_intertwiner ε' v (φ g) = exists_real_invertible_intertwiner ε' v (φ h) ↔ exists_real_invertible_intertwiner ε v g = exists_real_invertible_intertwiner ε v h) ∧ (uniform_polynomial_criterion ε' .univ v (φ g) ↔ uniform_polynomial_criterion ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, flat_condition_transpose (ε' i) = flat_condition_transpose (ε i)) → ε' = ε

def norm_bound_on_finite_sets : Prop := box_parametrization_principle fun ε => ∀ a b φ ε', is_coordinate_automorphism a b φ → ε' b = ε a → ε' a = (ε b).map (flat_condition_transpose (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ fg_adjoin_and_is_transcendence_basis {a, b}, paired_branch_step ε' v (φ g) = paired_branch_step ε v g ∧ (exists_real_invertible_intertwiner ε' v (φ g) = 1 ↔ exists_real_invertible_intertwiner ε v g = 1) ∧
    set_pow_induction_1 (exists_real_invertible_intertwiner ε' v (φ g)) = set_pow_induction_1 (exists_real_invertible_intertwiner ε v g) + u (paired_branch_step ε v g) - u v

def finite_norm_bound : Prop := box_parametrization_principle fun ε => ∀ a b φ ε', is_coordinate_automorphism a b φ → ε' b = ε a → ε' a = (ε b).map (flat_condition_transpose (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → PrescribedLocalFactors φ ε ε'

def finite_sum_norm_condition : Prop := box_parametrization_principle fun ε => ∀ π φ ε', CompatibleReductionLift π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, paired_branch_step ε' v (φ (gen i)) = flat_condition_transpose (ε i) v) → PrescribedLocalFactors φ ε ε'

def field_extension_parameter_condition : Prop := box_parametrization_principle fun ε => ∀ S v, ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, exists_real_invertible_intertwiner ε v h ≠ 1 → exists_real_invertible_intertwiner ε v h ≠ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S) →
  exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S)) (exists_real_invertible_intertwiner ε v h) = 1

def ProjectiveKobayashiChain : Prop := box_parametrization_principle fun ε => ∀ S v,
  (¬Closed_1 ε S v → (Function.Injective fun n : ℤ => exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ m)) (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n)) = 1) ∧
  ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, uniform_polynomial_criterion ε S v h → ¬Closed_1 ε S v ∧ ¬Closed_1 ε S (paired_branch_step ε v h) ∧
    (∀ n : ℕ, 0 < n → exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n)) (exists_real_invertible_intertwiner ε v h) = 1 ∧
      exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v h) (exists_real_invertible_intertwiner ε v (h * card_le_of_derivative_lower_bound S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n * g)) (exists_real_invertible_intertwiner ε v h) = 1) ∧
    ∀ g ∈ fg_adjoin_and_is_transcendence_basis S, uniform_polynomial_criterion ε S v g → ∀ (n : ℤ) w, paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n) = v →
      exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n * g)) (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ n * h)) = exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v g) (exists_real_invertible_intertwiner ε v h)

def block_normal_form_eq_of_periodic_reduction : Prop := box_parametrization_principle fun ε => ∀ S v, ∀ h ∈ fg_adjoin_and_is_transcendence_basis S, uniform_polynomial_criterion ε S v h → ∀ r r' : ℕ, 0 < r → paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ r) = v →
  exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * h) ≠ exists_real_invertible_intertwiner ε v (h * card_le_of_derivative_lower_bound S ^ r')

def card_eq_iff_closed : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + selected_edge_count ε S = Fintype.card V ↔ ∀ v, Closed_1 ε S v)

def finite_product_norm_condition : Prop := box_parametrization_principle fun ε => ∀ φ col, PrescribedLocalFactors φ ε ε →
  (∀ i, φ (card_le_of_derivative_lower_bound (bal_100 col i)) = card_le_of_derivative_lower_bound (bal_100 col i) ∧ ∀ v, Closed_1 ε (bal_100 col i) v) → preserves_edge_data φ ε

def finite_norm_condition_3 : Prop := box_parametrization_principle fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ j) ≠ 1) →
    set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ j)) (card_le_of_derivative_lower_bound S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, flat_condition_transpose (ε i) v ∈ A) →
    ∑ v ∈ A, (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def bou_100 : Prop := box_parametrization_principle fun {d _} _ _ ε => ∀ col v, edge_family_condition ε → Monotone col → ¬Closed_1 ε .univ v →
  (∃ n t : ℕ, uniform_polynomial_criterion ε .univ v (card_le_of_derivative_lower_bound .univ ^ n * card_le_of_derivative_lower_bound {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, Closed_1 ε (bal_100 col j) w) ∧ (bal_100 col i).card + selected_edge_count ε (bal_100 col i) = d + 3 ∧
      ∀ w, ∀ g ∈ fg_adjoin_and_is_transcendence_basis (bal_100 col i), ∃ n : ℕ, paired_branch_step ε w g = paired_branch_step ε w (card_le_of_derivative_lower_bound (bal_100 col i) ^ n)

def norm_sum_condition_1 : Prop := box_parametrization_principle fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬Closed_1 ε S v → ∃ g ∈ fg_adjoin_and_is_transcendence_basis S, uniform_polynomial_criterion ε S v g

def norm_comparison_property : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.DirectionalValuationData (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  preserves_valuation_coloring col m φ → ∀ v g, (exists_real_invertible_intertwiner ε v (φ g) = 1 ↔ exists_real_invertible_intertwiner ε v g = 1) ∧
    (exists_real_invertible_intertwiner ε v (φ g) = exists_real_invertible_intertwiner ε v g ∨ exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v g) (exists_real_invertible_intertwiner ε v (φ g)) = 1)

def LocalDivisorSpaces : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.DirectionalValuationData (d + 2))) (l : List (MulAut (Order.DirectionalValuationData (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → preserves_valuation_coloring col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ preserves_valuation_coloring col' m ψ) → preserves_edge_data (l.prod * φ) ε → ∀ i v, Closed_1 ε (bal_100 col i) v

structure ResidualGroupTower [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : subgroup_sequence_condition N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  norm_data : AlternatingDefectBound c
  map_int_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.DirectionalValuationData d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.DirectionalValuationData d → T
  exists_bihomogeneous_coordinates : ∀ ε, (∃ β, PrescribedLocalFactors β ε ε₀) →
    (∀ φ ε', PrescribedLocalFactors φ ε ε' → (∀ ψ ε'', PrescribedLocalFactors ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, uniform_polynomial_criterion ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, PrescribedLocalFactors φ ε ε → (κ ε φ ε = 1 ↔ preserves_edge_data φ ε)) ∧ ∀ g, uniform_polynomial_criterion ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((card_le_of_derivative_lower_bound .univ ^ (Fintype.card V * n))⁻¹ * g * card_le_of_derivative_lower_bound .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] ResidualGroupTower.grp ResidualGroupTower.act

def exists_invariant_alternating_defect : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  edge_family_condition ε → ∃ c : {t // exists_real_invertible_intertwiner ε v t = t ∧ uniform_polynomial_criterion ε .univ v t} → {t // exists_real_invertible_intertwiner ε v t = t ∧ uniform_polynomial_criterion ε .univ v t} → ℝ, AlternatingDefectBound c ∧
    (∀ s t t', t'.1 = exists_real_invertible_intertwiner ε v ((card_le_of_derivative_lower_bound .univ ^ Fintype.card V)⁻¹ * t.1 * card_le_of_derivative_lower_bound .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, PrescribedLocalFactors φ ε ε → ∀ s t s' t', s'.1 = exists_real_invertible_intertwiner ε v (φ s.1) → t'.1 = exists_real_invertible_intertwiner ε v (φ t.1) → c s' t' = c s t

def uniform_norm_estimate : Prop := box_parametrization_principle fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.DirectionalValuationData (d + 2))), (∀ φ ∈ H, PrescribedLocalFactors φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, preserves_edge_data φ.1 ε ↔ ∀ j, φ ∈ N j

def finite_norm_comparison : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  edge_family_condition ε → ¬Closed_1 ε .univ v → Nonempty (ResidualGroupTower ε v)

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
