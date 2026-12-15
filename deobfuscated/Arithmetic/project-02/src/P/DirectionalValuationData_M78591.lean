import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace w_arith.PolynomialLinearAlgebra_1.Order

def triangle_defect {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def cost_condition {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure AlternatingDefectBound {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |triangle_defect c r s t| ≤ 1 / 2
  exists_injective_partition_area_formula : cost_condition c

def finite_norm_estimate : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def finite_family_norm_condition : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, AlternatingDefectBound c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def exists_involution_transversal {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure NormalizedGroupWeight {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → exists_involution_transversal W g h = 1 ∨ exists_involution_transversal W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → exists_involution_transversal W δ g = 1
  height_one_prime_tower : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, exists_involution_transversal W (δ ^ n * g) h = 1

def equivariant_conjugation_shift_function : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), NormalizedGroupWeight W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, AlternatingDefectBound c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev DirectionalValuationData (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : DirectionalValuationData d := PresentedGroup.of i

def exists_eventual_affine_exponent (l : List (Fin d)) : DirectionalValuationData d := (l.map gen).prod

def CompatibleValuationFamily (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def con_101 : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def mul_eq_map_inv_of_inv_eq : List (Fin d) → ℤ
  | a :: b :: l => con_101 (some a) (some b) + mul_eq_map_inv_of_inv_eq (b :: l)
  | _ => 0

def set_pow_induction_1 (g : DirectionalValuationData d) : ℤ := mul_eq_map_inv_of_inv_eq (Classical.epsilon fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g)

def card_le_of_derivative_lower_bound (P : Finset (Fin d)) : DirectionalValuationData d := exists_eventual_affine_exponent ((List.finRange d).filter (· ∈ P))

def BoundedIntegralPolynomialData : Prop := ∀ (d : ℕ) (g : DirectionalValuationData d), ∃! l, CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g

def PolynomialIdentityWitness : Prop := ∀ d : ℕ, (∀ l : List (Fin d), CompatibleValuationFamily l → set_pow_induction_1 (exists_eventual_affine_exponent l) = mul_eq_map_inv_of_inv_eq l) ∧
  (∀ u v : List (Fin d), mul_eq_map_inv_of_inv_eq (u ++ v) = mul_eq_map_inv_of_inv_eq u + con_101 u.getLast? v.head? + mul_eq_map_inv_of_inv_eq v) ∧
  (∀ g : DirectionalValuationData d, set_pow_induction_1 g⁻¹ = -set_pow_induction_1 g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), CompatibleValuationFamily (u ++ v) → CompatibleValuationFamily (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent (u ++ v)) (exists_eventual_affine_exponent (u ++ w)) =
      con_101 u.getLast? v.head? + con_101 v.head? w.head? - con_101 u.getLast? w.head?

def norm_sum_condition : Prop := ∀ (d : ℕ) (g : DirectionalValuationData (d + 2)), ∀ h ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d + 2) Finset.univ),
  ∃ n : ℕ, exists_involution_transversal set_pow_induction_1 (card_le_of_derivative_lower_bound Finset.univ ^ n * g) h = 1

def normalized_group_weight_for_all_degrees : Prop := ∀ d : ℕ, NormalizedGroupWeight (set_pow_induction_1 (d := d + 2)) (card_le_of_derivative_lower_bound Finset.univ)

def initial_segment_factorization_and_nonpowers : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → card_le_of_derivative_lower_bound P ∉ Subgroup.zpowers (card_le_of_derivative_lower_bound (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → card_le_of_derivative_lower_bound Finset.univ = card_le_of_derivative_lower_bound P * card_le_of_derivative_lower_bound Pᶜ)

def is_coordinate_automorphism (a b : Fin d) (φ : MulAut (DirectionalValuationData d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def CompatibleReductionLift (π : Perm (Fin d)) (φ : MulAut (DirectionalValuationData d)) : Prop := ∀ p, φ (gen p) =
  (card_le_of_derivative_lower_bound {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * card_le_of_derivative_lower_bound {q | π p < q ∧ π⁻¹ q < p}

def finite_norm_condition : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, is_coordinate_automorphism a b φ) ∧ ∀ φ, is_coordinate_automorphism a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → CompatibleReductionLift π ψ → CompatibleReductionLift (swap a b * π) (φ * ψ)

def finite_norm_condition_2 : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (DirectionalValuationData d)), is_coordinate_automorphism a b φ → ∀ g, set_pow_induction_1 (φ g) = set_pow_induction_1 g

def permutation_induction_by_adjacent_swaps : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def perm_related (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def local_section_transform_pullback_1 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (DirectionalValuationData d),
  (∀ π π', perm_related π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, set_pow_induction_1 (lift π g) = set_pow_induction_1 g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map π.toEmbedding)

def subgroup_sequence_condition {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def norm_product_condition : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (DirectionalValuationData d)), subgroup_sequence_condition N

structure ResidualSubgroupSequence (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : subgroup_sequence_condition N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  norm_data : AlternatingDefectBound c
  map_int_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  eval_smul_coordinate : ∀ (g : G) t, z (g • t) = g • z t
  pair_witness_eq : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', perm_related π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  subtype_ext_eq : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] ResidualSubgroupSequence.grp ResidualSubgroupSequence.act

def residual_subgroup_sequence_nonempty : Prop := ∀ d : ℕ, Nonempty (ResidualSubgroupSequence (d + 2))

def kernel_continuity_condition {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def directional_finite_norm_condition : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), kernel_continuity_condition K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end w_arith.PolynomialLinearAlgebra_1.Order
