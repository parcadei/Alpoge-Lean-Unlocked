import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def SplitLieQuotient (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem SplitLieQuotient.symm {X Y : Module.End ℂ S} (h : SplitLieQuotient X Y) : SplitLieQuotient Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section h_arg_2339
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure CommutingAdjointFamily (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, SplitLieQuotient (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  commutator_eq_delta : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, SplitLieQuotient (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure FiniteRankApproximation (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  field_tower_derivation_property_of_uniformity : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def endomorphism_family_condition (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure AnticommutingAdjointFamily (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, SplitLieQuotient (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  anticommute : ∀ i j, e' i * e' j + e' j * e' i = 0
  operator_relations_of_anticommutation : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure SchwartzCoefficientIsometry (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure LadderOperatorRelations (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end h_arg_2339

def submodule_norm_condition_2 : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), SchwartzCoefficientIsometry co

def norm_extension_condition_1 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), SchwartzCoefficientIsometry co →
  Function.Injective co ∧ (∃ c c' π, LadderOperatorRelations co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def norm_comparison_condition_2 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), SchwartzCoefficientIsometry co → LadderOperatorRelations co c c' π → CommutingAdjointFamily c c' π

def norm_restriction_condition : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), SchwartzCoefficientIsometry co → LadderOperatorRelations co c c' π → FiniteRankApproximation c c' π

def norm_compatibility_condition : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), SchwartzCoefficientIsometry co → LadderOperatorRelations co c c' π → endomorphism_family_condition c

def PolynomialEliminationData : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), SchwartzCoefficientIsometry co → LadderOperatorRelations co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def norm_approximation_condition : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), AnticommutingAdjointFamily e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def submodule_norm_condition_1 : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  CommutingAdjointFamily c c' π → FiniteRankApproximation c c' π → endomorphism_family_condition c → SplitLieQuotient Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure ConePolynomialSystem where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  gamma_nonneg : 0 ≤ γ
  adj : SplitLieQuotient D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  split_lie_quotient_2 : SplitLieQuotient H H
  self_quotient : SplitLieQuotient G G
  split : H + (D * D' + D' * D) * G = 1
  mul_eq_zero_1 : D * H = 0
  mul_eq_zero_2 : D' * H = 0
  HD : H * D = 0
  mul_deriv_eq_zero : H * D' = 0
  lie_matrix_subgroup : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  field_tower_derivation_property_of_uniformity : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def normed_submodule_condition : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  SplitLieQuotient D D' → D * D = 0 → SplitLieQuotient π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : ConePolynomialSystem S, h.D = D ∧ h.D' = D'

def valuation_nat_cast_eq_one_of_ne_zero (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure AdjointDifferentialPairs (D D' P P' : Module.End ℂ S) : Prop where
  adj : SplitLieQuotient D D'
  sq : D * D = 0
  split_lie_quotient : SplitLieQuotient P P'
  mul_self_eq_zero_1 : P * P = 0
  sq' : D' * D' = 0
  p_prime_sq_zero : P' * P' = 0
  valuation_parameter_space : D * P + P * D = 0
  anticommute_d_p_prime : D * P' + P' * D = 0
  d_prime_anticommutes_p : D' * P + P * D' = 0
  anticommute_primes : D' * P' + P' * D' = 0
  etale_solution_det : P * P' + P' * P = D * D' + D' * D

structure WeightedTriangularSubstitution (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : SplitLieQuotient x x'
  normal : Commute x x'
  relative_quotient : SplitLieQuotient A A'
  transform_bivariate : Commute D x
  commute_d_prime_x_prime : Commute D' x'
  LocalScaleSystem : Commute P' x
  commute_p_x_prime : Commute P x'
  map_eq_sum_single : A = P * x - x * P
  eq_commutator : A' = x' * P' - P' * x'
  a_sq_zero : A * A = 0
  square_eq_zero : A' * A' = 0

structure KahlerPerturbation (h h₁ : ConePolynomialSystem S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : AdjointDifferentialPairs h.D h.D' P P'
  shift : WeightedTriangularSubstitution h.D h.D' P P' x x' A A'
  analytic_fraction_derivation : h₁.D = h.D + A
  divisor_update : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u

def ConePolynomialSystem.flat_condition_transpose (h : ConePolynomialSystem S) : ConePolynomialSystem S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  gamma_nonneg := h.gamma_nonneg
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  split_lie_quotient_2 := h.split_lie_quotient_2
  self_quotient := h.self_quotient
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  mul_eq_zero_1 := h.mul_eq_zero_2
  mul_eq_zero_2 := h.mul_eq_zero_1
  HD := h.mul_deriv_eq_zero
  mul_deriv_eq_zero := h.HD
  lie_matrix_subgroup := h.lie_matrix_subgroup
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  field_tower_derivation_property_of_uniformity := fun u => by rw [add_comm]; exact h.field_tower_derivation_property_of_uniformity u

theorem KahlerPerturbation.flat_condition_transpose {h h₁ : ConePolynomialSystem S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : KahlerPerturbation h h₁ P P' x x' A A' δ) :
    KahlerPerturbation h.flat_condition_transpose h₁.flat_condition_transpose P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.split_lie_quotient.symm, N.kahler.p_prime_sq_zero, N.kahler.sq, N.kahler.mul_self_eq_zero_1,
    N.kahler.anticommute_primes, N.kahler.d_prime_anticommutes_p, N.kahler.anticommute_d_p_prime, N.kahler.valuation_parameter_space, by
      rw [add_comm, N.kahler.etale_solution_det, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.relative_quotient.symm,
    N.shift.commute_d_prime_x_prime.neg_right, N.shift.transform_bivariate.neg_right, N.shift.commute_p_x_prime.neg_right, N.shift.LocalScaleSystem.neg_right,
    by rw [N.shift.eq_commutator]; noncomm_ring, by rw [N.shift.map_eq_sum_single]; noncomm_ring, N.shift.square_eq_zero, N.shift.a_sq_zero⟩
  analytic_fraction_derivation := N.divisor_update
  divisor_update := N.analytic_fraction_derivation
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [valuation_nat_cast_eq_one_of_ne_zero, ConePolynomialSystem.flat_condition_transpose] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [valuation_nat_cast_eq_one_of_ne_zero, ConePolynomialSystem.flat_condition_transpose] at this ⊢; linarith

def ConePolynomialSystem.term (h : ConePolynomialSystem S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def ScalarRetractionFamily (h h₁ : ConePolynomialSystem S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def BoundedPolynomialPresentation : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConePolynomialSystem S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), KahlerPerturbation h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    valuation_nat_cast_eq_one_of_ne_zero h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def submodule_norm_condition : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConePolynomialSystem S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), KahlerPerturbation h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → ScalarRetractionFamily h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def submodule_norm_bound : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConePolynomialSystem S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), KahlerPerturbation h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → ScalarRetractionFamily h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def exists_glued_residue_data (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def submodule_norm_bound_1 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : ConePolynomialSystem S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), KahlerPerturbation h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  ScalarRetractionFamily h h₁ A β w → ScalarRetractionFamily h.flat_condition_transpose h₁.flat_condition_transpose A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' v * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', exists_glued_residue_data (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end SmoothHypersurfaces_1.centralizes_rational_vector
