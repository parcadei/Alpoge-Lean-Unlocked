module
public import P.FiniteFamilyBoundOfListBound_M74175
public import P.SharpInequalityAt_M24050

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField IsDedekindDomain

abbrev IntegralFieldRealization (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def valuation_pow_degree_le_of_total_degree_le (w : IntegralFieldRealization L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : IntegralFieldRealization L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def exists_invariant_of_bounded_degree (w : IntegralFieldRealization L) (q : ℕ) (y : L) : ℝ := (valuation_pow_degree_le_of_total_degree_le w y : ℝ) / (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ)
def preserves_valuation_subring (w : IntegralFieldRealization L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def mem_and_fixed_by_compatible_automorphisms (w : IntegralFieldRealization L) (y : L) : Prop := ∀ g, preserves_valuation_subring w g → g y = y
end

def normalized_residue_map {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def residue_weighted_subobject {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (normalized_residue_map c x) Θ
def MonicPlaneModel {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def Bou_100 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ has_negligible_height κ m J H ∧ aeval t H = 0

def local_atlas_condition (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (y : WittCoordinateLift p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, MonicPlaneModel n (aeval x D * y w) (aeval x (b w))) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y R
def arithmetic_parameter_condition_2 (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → has_negligible_height k Q J D → (∀ f w, has_negligible_height k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → derivation_finset_prod M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : Option φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧ local_atlas_condition p n D (b f) (bi f) Q₀ (R f)) →
    Bou_100 κ m J fun l => t (.inl l)
def indexed_substitution_condition : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, arithmetic_parameter_condition_2 σ ν ζ φ n k κ m J₀ Q

structure NaturalScalarFamilyCondition (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  exists_rational_intertwiner_of_weight_vanishing : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  prime_ideal_matrix_lift : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  adjoint_conjugate_bracket_coordinates : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  ideal_multiplicity_le : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (prime_ideal_matrix_lift f i).Monic
namespace NaturalScalarFamilyCondition
variable {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def PolynomialTraceRealization : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (normalized_residue_map c x 𝒜.D) → residue_weighted_subobject c x Θ 𝒜.W = 0 →
  IsUnit (residue_weighted_subobject c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, residue_weighted_subobject c x (residue_weighted_subobject c x Θ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.prime_ideal_matrix_lift f i) = 0
def CommonFormallyEtaleHypersurfaceChart (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
    (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : WittCoordinateLift p ζ S) (β : S), IsUnit ((normalized_residue_map c x 𝒜.D).coeff 0) → MonicPlaneModel n (residue_weighted_subobject c x Θ 𝒜.W) 0 →
    (∀ i, (normalized_residue_map c x 𝒜.D).coeff 0 * Y i = (residue_weighted_subobject c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, MonicPlaneModel n (normalized_residue_map c x 𝒜.D * Z i) (residue_weighted_subobject c x (residue_weighted_subobject c x Θ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.adjoint_conjugate_bracket_coordinates f i))) →
    (normalized_residue_map c x 𝒜.D).coeff 0 * β = (residue_weighted_subobject c x Θ (𝒜.be f)).coeff 0 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def field_range_le_of_ratios_generate (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def integer_constraint_entry (f : φ) (i : η) : L := residue_weighted_subobject c (field_range_le_of_ratios_generate t L) ϑ (𝒜.y f i) / normalized_residue_map c (field_range_le_of_ratios_generate t L) 𝒜.D
def bilinear_map_mem_of_compatible (f : φ) : L := residue_weighted_subobject c (field_range_le_of_ratios_generate t L) ϑ (𝒜.be f) / normalized_residue_map c (field_range_le_of_ratios_generate t L) 𝒜.D
def definable_exists_coordinates (f : φ) (i : ζ) : L := residue_weighted_subobject c (field_range_le_of_ratios_generate t L) ϑ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)
def mixed_monomial_coordinate (f : φ) (i : ζ) : L := residue_weighted_subobject c (field_range_le_of_ratios_generate t L) (𝒜.definable_exists_coordinates c t ϑ f i) (𝒜.adjoint_conjugate_bracket_coordinates f i) / normalized_residue_map c (field_range_le_of_ratios_generate t L) 𝒜.D
end NaturalScalarFamilyCondition
def arithmetic_local_condition_2 : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (infinite_place_bounds_1 k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.prime_ideal_matrix_lift f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * derivation_finset_prod (c g) ≤ J) → 𝒜.PolynomialTraceRealization c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → normalized_residue_map c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (normalized_residue_map c t)).Separable) →
      M ≠ 0 → derivation_finset_prod M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → IntegralFieldRealization L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L))).Splits →
        (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L))).Splits) → residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.bilinear_map_mem_of_compatible c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.integer_constraint_entry c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.mixed_monomial_coordinate c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.ideal_multiplicity_le (cls q) = false → δ < (q : ℕ) ∧ ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝒜.definable_exists_coordinates c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.integer_constraint_entry c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.mixed_monomial_coordinate c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (exists_invariant_of_bounded_degree (w q) q (𝒜.bilinear_map_mem_of_compatible c t ϑ (cls q)) - 1 - if 𝒜.ideal_multiplicity_le (cls q) then (C * (infinite_place_bounds_1 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (R : φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k ∧
              R f ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) infinite_place_bounds_1 ∧ 𝒜.CommonFormallyEtaleHypersurfaceChart c p n f Q₀ (R f)) →
        Bou_100 κ m J fun l => t (.inl l)

structure ProjectiveImageCriterion (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  normalized_coordinate_ratio : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  algebraic_of_affine_coordinates : ∀ β, rk β ≤ s
  adjoin_bound_of_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ProjectiveImageCriterion
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def PolynomialTraceRealization : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (normalized_residue_map c T 𝓜.dl) →
  residue_weighted_subobject c T Θ 𝓜.W = 0 → (∀ f, normalized_residue_map c T 𝓜.dl * v f = residue_weighted_subobject c T Θ (𝓜.el f)) →
  IsUnit (residue_weighted_subobject c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ residue_weighted_subobject c T (residue_weighted_subobject c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, normalized_residue_map c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * normalized_residue_map c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * normalized_residue_map c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  residue_weighted_subobject c (fun i => (t i : L)) ϑ (𝓜.el f) / normalized_residue_map c (fun i => (t i : L)) 𝓜.dl
open Classical in
def exi_112 (t : Fin s → ℚ) (ϑ : L) (w : IntegralFieldRealization L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ProjectiveImageCriterion
def arithmetic_dedekind_domain_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * derivation_finset_prod (c g) ≤ J) → 𝓜.PolynomialTraceRealization c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → normalized_residue_map c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (normalized_residue_map c t)).Separable) →
      E ≠ 0 → Q * derivation_finset_prod E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → IntegralFieldRealization L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (normalized_residue_map c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (normalized_residue_map c fun i => (t i : L))).Splits) → residue_weighted_subobject c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (exists_invariant_of_bounded_degree (w q) q (𝓜.val c t ϑ (𝓜.normalized_coordinate_ratio (β q))) - 𝓜.exi_112 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.normalized_coordinate_ratio βi))‖ →
        Bou_100 κ m J t

end w_arith.exists_symplectic_action_with_shift.Core
