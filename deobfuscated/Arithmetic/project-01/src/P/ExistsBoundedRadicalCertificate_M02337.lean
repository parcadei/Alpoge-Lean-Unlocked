import P.IsForm_M83125
import P.ExistsGluedResidueData_M63090

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : GeneratedDegreeBound n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def ideal_sheaf_locus_condition (F : GeneratedDegreeBound n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def SearchEncodingBounds : Prop := ∀ n d : ℕ, (∀ (F G : GeneratedDegreeBound n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : GeneratedDegreeBound n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → GeneratedDegreeBound n) (F : GeneratedDegreeBound n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (tends_to_order d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → GeneratedDegreeBound n) (t₀ : ℂ), CompatibleValuedDerivations d Φ t₀ → tends_to_order d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → GeneratedDegreeBound n, CompatibleValuedDerivations d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, curve_at_point_condition Φ (η t) t) ∧ ∀ η, curve_at_point_condition Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def multilinear_bounds_and_analyticity : Prop := ∀ (n d : ℕ) (B₀ : GeneratedDegreeBound n →ₗ[ℂ] ℂ) (B₁ : GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n →ₗ[ℂ] ℂ)
  (B₂ : GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : GeneratedDegreeBound n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → GeneratedDegreeBound n) (t₀ : ℂ), CompatibleValuedDerivations d ζ t₀ → CompatibleValuedDerivations d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def intermediate_field_valuation_extension_condition_3 : Prop := ∀ (n d : ℕ) (F : GeneratedDegreeBound n), 1 ≤ d → F.IsHomogeneous d → (IsSmoothForm_1 F ↔ ideal_sheaf_locus_condition F) ∧
  (ideal_sheaf_locus_condition F → ∀ i, ∃ N : ℕ, (X i : GeneratedDegreeBound n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def form_perturbation_gradient_bound : Prop := ∀ (n d : ℕ) (F : GeneratedDegreeBound n), 1 ≤ d → IsForm_1 d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : GeneratedDegreeBound n,
  ζ.IsHomogeneous d → size ζ < δ → IsForm_1 d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def constant_on_forms_of_locally_constant : Prop := ∀ (n d : ℕ) (r : GeneratedDegreeBound n → ℕ), 1 ≤ d → (∀ F, IsForm_1 d F → ∃ δ > (0 : ℝ), ∀ ζ : GeneratedDegreeBound n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, IsForm_1 d F → IsForm_1 d G → r F = r G

def analytic_measure_condition_1 : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → IsSmoothForm_1 F → IsSmoothForm_1 (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def radical_certificate_analytic_extension : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → GeneratedDegreeBound n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → CompatibleValuedDerivations d Φ t₀ → CompatibleValuedDerivations d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → GeneratedDegreeBound n)
    (F : GeneratedDegreeBound n), Tendsto g l (𝓝 g₀) → tends_to_order d l Φ F → tends_to_order d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → GeneratedDegreeBound n) (η : GeneratedDegreeBound n) (t₀ : ℂ), CompatibleValuedDerivations d Φ t₀ → curve_at_point_condition Φ η t₀ →
    curve_at_point_condition (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    curve_at_point_condition (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def analytic_measure_condition : Prop := ∀ (n d : ℕ) (F g : GeneratedDegreeBound n), 2 ≤ d → IsForm_1 d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def ConvexProjectionFamily : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure ProjectiveImageCriterion where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : GeneratedDegreeBound n →ₐ[ℂ] Module.End ℂ S
  m' : GeneratedDegreeBound n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : CommutingAdjointFamily c c' π
  top : FiniteRankApproximation c c' π
  modular_condition : endomorphism_family_condition c
  operator_relations_of_anticommutation : AnticommutingAdjointFamily e e'
  aeval_tower_eq_eval_map : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  mass_eq_sum : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  map_mem_of_mem_adjoin_1 : ∀ g, SplitLieQuotient (m g) (m' g)
  computable_snd_fst : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  map_eq_one : l w = 1
  vanishes_on_left : ∀ i u, l (e (.inl i) u) = 0
  right_eq_left : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace ProjectiveImageCriterion
variable (M : ProjectiveImageCriterion n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : GeneratedDegreeBound n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : GeneratedDegreeBound n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : GeneratedDegreeBound n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : GeneratedDegreeBound n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : GeneratedDegreeBound n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : GeneratedDegreeBound n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure ConjugateLinearMultiplicativity : Prop where
  split_lie_quotient_1 : ∀ i, SplitLieQuotient (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  is_rat_smul : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  valuation_le_of_map_le : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  f670928 : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  valuation_norm : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  paired_coordinate_norm : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def local_value_condition (d : ℕ) (F : GeneratedDegreeBound n) : Prop :=
  (∀ g : GeneratedDegreeBound n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * valuation_nat_cast_eq_one_of_ne_zero (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * valuation_nat_cast_eq_one_of_ne_zero (M.D F) (M.D' F) u

end ProjectiveImageCriterion

def projective_image_principle (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], ProjectiveImageCriterion n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : ProjectiveImageCriterion n S), Q n S M

def exponent_growth_condition : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (ProjectiveImageCriterion n S)

def EquivariantRadialContraction : Prop := projective_image_principle fun _ _ _ _ M => M.ConjugateLinearMultiplicativity

def paired_operator_anticommutator_identity : Prop := projective_image_principle fun n _ _ _ M => ∀ F : GeneratedDegreeBound n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def analytic_measure_condition_2 : Prop := projective_image_principle fun n _ _ _ M => ∀ F : GeneratedDegreeBound n, AdjointDifferentialPairs (M.D F) (M.D' F) (M.P F) (M.P' F)

def analytic_measure_condition_3 : Prop := projective_image_principle fun n _ _ _ M => ∀ F ζ : GeneratedDegreeBound n,
  WeightedTriangularSubstitution (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def ValuationIntegralityCriterion : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def analytic_integrability_hypothesis : Prop := projective_image_principle fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def analytic_function_measure_condition : Prop := projective_image_principle fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → GeneratedDegreeBound n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : GeneratedDegreeBound n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def radical_certificate_analytic_growth : Prop := projective_image_principle fun n _ _ _ M => ∀ (g : GeneratedDegreeBound n) (h : Fin n → GeneratedDegreeBound n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def analytic_measure_bound : Prop := projective_image_principle fun n _ _ _ M => ∀ (d : ℕ) (F : GeneratedDegreeBound n), 2 ≤ d → IsForm_1 d F → M.local_value_condition d F

def Uniform_1 : Prop := projective_image_principle fun n _ _ _ M => ∀ (d : ℕ) (F : GeneratedDegreeBound n), 2 ≤ d → M.local_value_condition d F → ∃ C > (0 : ℝ),
  ∀ ζ : GeneratedDegreeBound n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * valuation_nat_cast_eq_one_of_ne_zero (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * valuation_nat_cast_eq_one_of_ne_zero (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * valuation_nat_cast_eq_one_of_ne_zero (M.D F) (M.D' F) v * valuation_nat_cast_eq_one_of_ne_zero (M.D F) (M.D' F) u

def analytic_measure_bound_2 : Prop := projective_image_principle fun n S _ _ M => ∀ (d : ℕ) (F : GeneratedDegreeBound n), 2 ≤ d → F.IsHomogeneous d → M.local_value_condition d F →
  ∃ h : ConePolynomialSystem S, h.D = M.D F ∧ h.D' = M.D' F

def measured_family_condition : Prop := projective_image_principle fun n S _ _ M => ∀ (d : ℕ) (F ξ : GeneratedDegreeBound n) (φ : GeneratedDegreeBound n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ tangent_1 F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def Closed_1 : Prop := projective_image_principle fun n _ _ _ M => ∀ (d : ℕ) (F ξ : GeneratedDegreeBound n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ tangent_1 F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def IntegralDifferentialBasis {r : ℕ} (h : ConePolynomialSystem S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def exists_invertible_matrix_of_embeddings {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def exists_bounded_radical_certificate {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def derivation_coordinate_condition {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, exists_bounded_radical_certificate (U *ᵥ β) ≤ exists_bounded_radical_certificate β + exists_bounded_radical_certificate (Tᴴ *ᵥ β) - exists_bounded_radical_certificate (T *ᵥ β) + ε * exists_bounded_radical_certificate β) ∧
    ∀ β, exists_bounded_radical_certificate (V *ᵥ β) ≤ exists_bounded_radical_certificate β + exists_bounded_radical_certificate (T *ᵥ β) - exists_bounded_radical_certificate (Tᴴ *ᵥ β) + ε * exists_bounded_radical_certificate β

def reindexed_weighted_element : Prop := projective_image_principle fun n S _ _ M => ∀ (d r : ℕ) (F : GeneratedDegreeBound n) (h : ConePolynomialSystem S) (b : Fin r → S), 1 ≤ d → IsForm_1 d F →
  h.D = M.D F → IntegralDifferentialBasis h b → (∀ ξ η, Commute (exists_invertible_matrix_of_embeddings b (M.m ξ)) (exists_invertible_matrix_of_embeddings b (M.m η))) ∧
    ∀ ξ : GeneratedDegreeBound n, ξ.IsHomogeneous d → IsNilpotent (exists_invertible_matrix_of_embeddings b (M.m ξ)) ∧ (exists_invertible_matrix_of_embeddings b (M.m ξ) = 0 ↔ ξ ∈ tangent_1 F)

def Fra_100 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : ConePolynomialSystem S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, IntegralDifferentialBasis h b) ∧
  ∀ (h h₁ : ConePolynomialSystem S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), KahlerPerturbation h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), IntegralDifferentialBasis h b → IntegralDifferentialBasis h₁ b₁ → ∃ U V, derivation_coordinate_condition (exists_invertible_matrix_of_embeddings b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' v * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * exists_invertible_matrix_of_embeddings b₁ y * U - exists_invertible_matrix_of_embeddings b (exists_glued_residue_data (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure CommutingNilpotentFamily (d r : ℕ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, IsForm_1 d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, IsForm_1 d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, IsForm_1 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangent_1 F)
  frame : ∀ F, IsForm_1 d F → ∃ (B₁ : GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : GeneratedDegreeBound n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, derivation_coordinate_condition (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : GeneratedDegreeBound n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def exists_matrix_valued_linear_family : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), CommutingNilpotentFamily d r θ

end SmoothHypersurfaces_1.centralizes_rational_vector
