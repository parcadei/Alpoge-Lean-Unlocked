module
public import P.PrimeFieldCondition_M93139
public import P.PolynomialOrderTransfer_M90796
public import P.GaloisDescentCondition_M59555

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.exists_symplectic_action_with_shift.Core

abbrev FramedExponentData (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def FramedExponentData.witt_root_ceiling_bounds (f : FramedExponentData B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def FramedExponentData.exi_112 (f : FramedExponentData B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def FramedExponentData.framed_exponent_bound_1 (l c W : ℕ) (f : FramedExponentData B s A) : ℕ :=
  if f.2.1 = 0 then (if f.witt_root_ceiling_bounds = 0 then 0 else min (l + c + ∑ i, (f.witt_root_ceiling_bounds i).natAbs) W) else W

abbrev integral_parameter_family (γ Φ B : Type) (s A : ℕ) :=
  NaturalScalarFamilyCondition γ (Fin s ⊕ FramedExponentData B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (FramedExponentData B s A)

def projective_image_bound_1 (𝓜 : ProjectiveImageCriterion γ s Φ B) (l c W D₀ : ℕ) (𝒜 : integral_parameter_family γ Φ B s A) : Prop :=
  let exists_polynomial_lift_with_support := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ FramedExponentData B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.ideal_multiplicity_le f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map exists_polynomial_lift_with_support ∧ (∀ f, 𝒜.prime_ideal_matrix_lift f none = Polynomial.X ∧ 𝒜.exists_rational_intertwiner_of_weight_vanishing f none = 0) ∧
  (∀ f i, 𝒜.prime_ideal_matrix_lift f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map exists_polynomial_lift_with_support ∧ 𝒜.exists_rational_intertwiner_of_weight_vanishing f (some i) = (𝓜.el (𝓜.fr f.1 i)).map exists_polynomial_lift_with_support) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ FramedExponentData B s A × Bool → S) (Θ : S),
    let D := normalized_residue_map κ x 𝒜.D
    let dl := normalized_residue_map κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * residue_weighted_subobject κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ residue_weighted_subobject κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.witt_root_ceiling_bounds i + f.exi_112)).toNat * residue_weighted_subobject κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.witt_root_ceiling_bounds i + f.exi_112).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.framed_exponent_bound_1 l c W * residue_weighted_subobject κ x Θ (𝒜.be f) = D * el (𝓜.normalized_coordinate_ratio f.1) ^ l ∧
      residue_weighted_subobject κ x 0 (𝒜.adjoint_conjugate_bracket_coordinates f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.witt_root_ceiling_bounds i).toNat * residue_weighted_subobject κ x Ξ (𝒜.adjoint_conjugate_bracket_coordinates f (some i)) = D * u ^ (-f.witt_root_ceiling_bounds i).toNat * Ξ

def exists_integral_family_with_projective_bound : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (group_action_of_lie_data : FramedExponentData B s A),
  ∃ 𝒜 : integral_parameter_family γ Φ B s A, 𝒜.inf = group_action_of_lie_data ∧ projective_image_bound_1 𝓜 l c W D₀ 𝒜

def exists_residue_weighted_representation : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.PolynomialTraceRealization c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : InvertibleGeneratorFrames ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.exists_scaled_comparison_maps β = M.gen (𝓜.normalized_coordinate_ratio β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (normalized_residue_map c T 𝓜.dl) → residue_weighted_subobject c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, normalized_residue_map c T 𝓜.dl * χ (M.gen f) = residue_weighted_subobject c T Θ (𝓜.el f)

def exists_bounded_singular_etale_chart : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : integral_parameter_family γ Φ B s A), projective_image_bound_1 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.PolynomialTraceRealization κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => 2 ^ l + 1)
        (R : FramedExponentData B s A → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ weight_filtration_1 p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ weight_filtration_1 p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.CommonFormallyEtaleHypersurfaceChart κ p (2 ^ l + 1) f Q₀ (R f)

def number_field_integrality_condition_39 : Prop := exists_residue_weighted_representation → (∀ (p : ℕ) [Fact p.Prime], comparison_map_specialization_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p)) → exists_bounded_singular_etale_chart

def companion_polynomial_absolute_value_bound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, derivation_finset_prod (κ g) ≤ J) → 𝓜.PolynomialTraceRealization κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → normalized_residue_map κ t 𝓜.dl ≠ 0 →
    residue_weighted_subobject κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ derivation_finset_prod v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def archimedean_bound_4 : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ has_scaled_derivative_denominators δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (normalized_coordinate_ratio : B → Φ) (w : Nat.Primes → IntegralFieldRealization L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + has_scaled_derivative_denominators ≤ A → v ≠ 0 → E ≠ 0 → derivation_finset_prod v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (x (fr (β q) i)))) →
  ∃ (a : FramedExponentData B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → FramedExponentData B s A)
    (group_action_of_lie_data : FramedExponentData B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : FramedExponentData B s A => x (normalized_coordinate_ratio f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.framed_exponent_bound_1 l c W)
    let All := fun (f : FramedExponentData B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.witt_root_ceiling_bounds i + f.exi_112) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.witt_root_ceiling_bounds i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All group_action_of_lie_data (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (exists_invariant_of_bounded_degree (w q) q (x (normalized_coordinate_ratio (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (normalized_coordinate_ratio βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (derivation_finset_prod E + δ ^ 2) ≤
      (∑ q ∈ Ps, (exists_invariant_of_bounded_degree (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (has_scaled_derivative_denominators : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b group_action_of_lie_data)‖

def valuation_bound_of_integral_scaled_inverses : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |exists_invariant_of_bounded_degree w q y| ≤ padicValInt q v

def arithmetic_integrality_condition : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → exists_invariant_of_bounded_degree w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → exists_invariant_of_bounded_degree w q (y * y') = exists_invariant_of_bounded_degree w q y + exists_invariant_of_bounded_degree w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ exists_invariant_of_bounded_degree w q y) ∧ (w.valuation L y = 1 ↔ exists_invariant_of_bounded_degree w q y = 0)

def number_field_integral_condition_2 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def number_field_integrality_condition_38 : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (triple_iterate_le_of_ack_bound : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → triple_iterate_le_of_ack_bound q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = derivation_finset_prod v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * derivation_finset_prod v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = triple_iterate_le_of_ack_bound q

def sum_log_primes_le_of_divisibility : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ derivation_finset_prod v / A + derivation_finset_prod E + δ ^ 2

def integral_generator_condition_3 : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def integral_basis_condition_3 : Prop := number_field_integral_condition_2 → integral_generator_condition_3

def archimedean_bound_of_absolute_value_conditions : Prop := galois_descent_condition_2 → valuation_bound_of_integral_scaled_inverses → arithmetic_integrality_condition → number_field_integral_condition_2 → number_field_integrality_condition_38 → sum_log_primes_le_of_divisibility → integral_generator_condition_3 → archimedean_bound_4

def integral_norm_condition : Prop := exists_integral_family_with_projective_bound → exists_bounded_singular_etale_chart → companion_polynomial_absolute_value_bound → archimedean_bound_4 → number_field_integrality_condition_38 → arithmetic_local_condition_2 → arithmetic_dedekind_domain_condition

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
