import P.ExistsIntermediateFieldWithIndepGenera_M33801

set_option autoImplicit false
noncomputable section
namespace Ana_100.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev ProductFieldAutomorphism := ℂ ≃+* ℂ
instance : MeasurableSpace ProductFieldAutomorphism := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev PadicComplexValuation (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure ProductFieldAutomorphism) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : ProductFieldAutomorphism, Real.log ‖τ ∘ x‖ ∂P
structure AutomorphismHeightMeasure where
  P : Measure ProductFieldAutomorphism
  analytic_component_size : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : ProductFieldAutomorphism => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev AutomorphismHeightMeasure.h (A : AutomorphismHeightMeasure) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def AutomorphismHeightMeasure.lie_subspace_compatible (A : AutomorphismHeightMeasure) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure ConjugateIntegralOrder extends AutomorphismHeightMeasure where
  exists_spanning_field_generators : toAutomorphismHeightMeasure.lie_subspace_compatible

section differential_membership_iff
variable {ι κ κ' : Type}
def period_solution_locus (p : Ideal (PadicComplexValuation ι)) : Set (ι → ℂ) := {x | p ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ x}
def ev (s : κ → PadicComplexValuation ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def exists_ring_maps_with_nilpotent_images (τ : ProductFieldAutomorphism) (s : κ → PadicComplexValuation ι) : κ → PadicComplexValuation ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def transport_ideal (τ : ProductFieldAutomorphism) (p : Ideal (PadicComplexValuation ι)) : Ideal (PadicComplexValuation ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : PadicComplexValuation ι →+* PadicComplexValuation ι)
def gen (p : Ideal (PadicComplexValuation ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ period_solution_locus p | eval x g ≠ 0}
def RelationTerm (p : Ideal (PadicComplexValuation ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (PadicComplexValuation ι ⧸ p) = r
abbrev RootCorootAxioms (p : Ideal (PadicComplexValuation ι)) := Submodule ℂ (PadicComplexValuation ι ⧸ p)
def map_aeval_eq_zero_of_ker_le (p : Ideal (PadicComplexValuation ι)) (s : κ → PadicComplexValuation ι) : RootCorootAxioms p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (PadicComplexValuation ι)} (B L : RootCorootAxioms p) : Prop := ∃ (g : PadicComplexValuation ι ⧸ p) (N : RootCorootAxioms p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def vanishing_of_homogeneous_saturation (ι : Type) : Option ι → PadicComplexValuation ι := fun o => o.elim 1 X
def ContainsSpecialLinear_1 (p : Ideal (PadicComplexValuation ι)) (s : κ → PadicComplexValuation ι) : Prop := ∃ m, Sub (map_aeval_eq_zero_of_ker_le p (vanishing_of_homogeneous_saturation ι)) (map_aeval_eq_zero_of_ker_le p s ^ (m + 1))
def has_hilbert_growth {p : Ideal (PadicComplexValuation ι)} (L : RootCorootAxioms p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : RootCorootAxioms p, b₀.FG ∧ ∀ b : RootCorootAxioms p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def projection_inverse_identities {r : ℕ} (p : Ideal (PadicComplexValuation ι)) (q : Fin (r + 1) → PadicComplexValuation ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ period_solution_locus p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def ReductionCompatible {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def measure_valuation_compatibility {r : ℕ} (p : Ideal (PadicComplexValuation ι)) (q : Fin (r + 1) → PadicComplexValuation ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ projection_inverse_identities p q t).encard ∂ν
structure bounded_correction_condition (ι : Type) where
  n : ℕ
  a : Fin n → PadicComplexValuation ι
  b : Fin n → PadicComplexValuation ι
  t : NNReal
def bounded_correction_condition.at (ψ : bounded_correction_condition ι) (τ : ProductFieldAutomorphism) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (exists_ring_maps_with_nilpotent_images τ ψ.a) z‖ ‖ev (exists_ring_maps_with_nilpotent_images τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (exists_ring_maps_with_nilpotent_images τ ψ.a) z‖) ‖ev (exists_ring_maps_with_nilpotent_images τ ψ.b) z‖)
def DifferentialHeightData (χ : ProductFieldAutomorphism → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev NatBoundIndex (ι : Type) := ProductFieldAutomorphism → Measure (ι → ℂ)
variable (A : ConjugateIntegralOrder)
def NatBoundIndex.AffineRelationSystem (p : Ideal (PadicComplexValuation ι)) (m : NatBoundIndex ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (period_solution_locus (transport_ideal τ p))ᶜ = 0) ∧
  (∀ ψ : bounded_correction_condition ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def field_tower_derivation_property_of_uniformity (m : NatBoundIndex ι) (χ : ProductFieldAutomorphism → ℝ) (ψ : bounded_correction_condition ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def valued_derivation_condition_1 [Fintype κ] (p : Ideal (PadicComplexValuation ι)) (s : κ → PadicComplexValuation ι) (η : ℝ) (m : NatBoundIndex ι) : Prop := m.AffineRelationSystem A p ∧
  ∀ n (χ : Fin n → ProductFieldAutomorphism → ℝ) (ψ : Fin n → bounded_correction_condition ι), (∀ i, DifferentialHeightData (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, field_tower_derivation_property_of_uniformity A m (χ i) (ψ i) y
def ideal_filter_condition (p : Ideal (PadicComplexValuation ι)) (𝓕 : Filter (ι → ℂ)) (μ : NatBoundIndex ι) : Prop := μ.AffineRelationSystem A p ∧ ∀ χ ψ, DifferentialHeightData χ → Tendsto (field_tower_derivation_property_of_uniformity A μ χ ψ) 𝓕 (𝓝 0)
end differential_membership_iff

structure PeriodGrowthBounds (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (PadicComplexValuation κ)
  F : κ → PadicComplexValuation κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ period_solution_locus J, ∀ c : ℂ, c • x ∈ period_solution_locus J
  maps : Set.MapsTo (ev F) (period_solution_locus J) (period_solution_locus J)
  nz : ∀ x ∈ period_solution_locus J, ev F x = 0 → x = 0
attribute [instance] PeriodGrowthBounds.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : ConjugateIntegralOrder)
def transfer_derivation_bounds (C : PeriodGrowthBounds d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def transfer_invariant_valuation_predicate {κ : Type} [Fintype κ] (F : κ → PadicComplexValuation κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def PeriodGrowthBounds.FermionicVacuumRelations (C : PeriodGrowthBounds d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (PadicComplexValuation ι)) (C : I → PeriodGrowthBounds d) (s : ∀ i, (C i).κ → PadicComplexValuation ι)
def power_series_evaluation_condition : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (period_solution_locus p) (period_solution_locus (C i).J) ∧ ∃ k, s i k ∉ p
def cont_diff_at_smul_fderiv_apply : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => transfer_derivation_bounds A (C i) (ev (s i) x)) (𝓝 0)
def exists_ring_model_of_product_independence (l : ℕ) : (∀ i, (C i).κ) → PadicComplexValuation ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def measure_compatibility [Fintype ι] (τ : ProductFieldAutomorphism) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ transport_ideal τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ period_solution_locus (transport_ideal τ p) ∧ ∀ i, ev (exists_ring_maps_with_nilpotent_images τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → PadicComplexValuation ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, measure_valuation_compatibility (transport_ideal τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ ContainsSpecialLinear_1 (transport_ideal τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ period_solution_locus (transport_ideal τ p),
        ‖ev (exists_ring_maps_with_nilpotent_images τ (exists_ring_model_of_product_independence C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (exists_ring_maps_with_nilpotent_images τ (exists_ring_model_of_product_independence C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, transfer_invariant_valuation_predicate (exists_ring_maps_with_nilpotent_images τ (C i).F) d (ev (exists_ring_maps_with_nilpotent_images τ (s i)) (γ z))) atTop D
def projective_point_field_condition {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  power_series_evaluation_condition (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (cont_diff_at_smul_fderiv_apply A (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def is_admissible_height_set (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def mul_volume_ball_le_lintegral_of_circle_average (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def complex_ideal_condition_1 {ι : Type} (c : Finset ℂ) (p : Ideal (PadicComplexValuation ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def uniform_analytic_principle (P : ∀ (ι : Type) [Fintype ι], Ideal (PadicComplexValuation ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, RelationTerm p r → P ι p r

def valuation_matrix_subring : Prop := ∀ (B : Type) (P : PadicComplexValuation B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def intermediate_field_matrix_condition_4 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def measurable_field_family {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def normalized_weight_valuation_condition : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  measurable_field_family μ σ → ∃ σ' : L → Ω → ℂ, measurable_field_family μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def exists_automorphism_measure_with_same_law : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), measurable_field_family μ σ →
  ∃ P : Measure ProductFieldAutomorphism, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def automorphism_height_estimates : Prop := ∀ (A : AutomorphismHeightMeasure) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : ProductFieldAutomorphism => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : ProductFieldAutomorphism, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : ProductFieldAutomorphism, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def Pad_200 {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def valuation_conditions_comap_iff : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), Pad_200 v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  height_data_reindex : Pad_200 v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  analytic_component_size : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : measurable_field_family μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  exists_spanning_field_generators : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def number_field_absolute_value_condition_50 : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def absolute_value_hypothesis : Prop := valuation_matrix_subring → valuation_conditions_comap_iff → number_field_absolute_value_condition_50 → Nonempty Base
def analytic_differentiation_principle : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure ProductFieldAutomorphism, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def archimedean_bound_condition_10 : Prop := intermediate_field_matrix_condition_4 → analytic_differentiation_principle → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def absolute_value_comparison_condition_3 : Prop := normalized_weight_valuation_condition → exists_automorphism_measure_with_same_law → analytic_differentiation_principle → ∀ b : Base, ∃ P : Measure ProductFieldAutomorphism, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : ProductFieldAutomorphism => Real.log ‖τ a‖) P
def bounded_field_elements_2 : Prop := automorphism_height_estimates → ∀ (A : AutomorphismHeightMeasure) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : ProductFieldAutomorphism, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def number_field_absolute_value_condition_51 : Prop := automorphism_height_estimates → ∀ (A : AutomorphismHeightMeasure) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.lie_subspace_compatible
def embedded_height_eq_normalized_log_height : Prop := ∃ A : ConjugateIntegralOrder, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def absolute_value_bound_36 : Prop := Nonempty Base → intermediate_field_matrix_condition_4 → normalized_weight_valuation_condition → exists_automorphism_measure_with_same_law → analytic_differentiation_principle → automorphism_height_estimates → archimedean_bound_condition_10 → absolute_value_comparison_condition_3 → bounded_field_elements_2 → number_field_absolute_value_condition_51 → embedded_height_eq_normalized_log_height
def absolute_value_comparison_14 : Prop := ∀ (A : ConjugateIntegralOrder) (τ : ProductFieldAutomorphism), ∃ A' : ConjugateIntegralOrder, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def local_conjugate_weight_compatibility : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → PadicComplexValuation ι) (g : PadicComplexValuation ι), aeval y g ≠ 0 →
  (gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y)) = gen (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ fun k => aeval y (a k) / aeval y g)
def eventual_linear_change_height_criterion : Prop := uniform_analytic_principle fun ι _ p r => (∀ B L M : RootCorootAxioms p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → PadicComplexValuation ι), ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ y = p → (∃ k, s k ∉ p) →
    (ContainsSpecialLinear_1 p s ↔ ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators fun k => aeval y (s k)) = r) ∧ (ContainsSpecialLinear_1 p s → ∀ B : RootCorootAxioms p, B.FG → ∃ m, Sub B (map_aeval_eq_zero_of_ker_le p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → PadicComplexValuation ι) (j : ℕ), ContainsSpecialLinear_1 p s' → ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, has_hilbert_growth (map_aeval_eq_zero_of_ker_le p s' * map_aeval_eq_zero_of_ker_le p s ^ b) r δ → c * b ^ j ≤ δ
def coordinate_linear_map_2 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, map_aeval_eq_zero_of_ker_le p s ^ (n + 1) ≤ (map_aeval_eq_zero_of_ker_le p fun i => ∑ k, (a i k + ζ i k) • s k) * map_aeval_eq_zero_of_ker_le p s ^ n
def padic_complex_absolute_value_condition : Prop := uniform_analytic_principle fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι), ContainsSpecialLinear_1 p s → ∃ δ, has_hilbert_growth (map_aeval_eq_zero_of_ker_le p s) r δ) ∧ ∀ (L L' : RootCorootAxioms p) δ, L.FG → L'.FG →
  has_hilbert_growth L r δ → (∀ a > 0, has_hilbert_growth (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → has_hilbert_growth L' r δ) ∧ ∀ δ', has_hilbert_growth L' r δ' → Sub L L' → δ ≤ δ'
def polynomial_identity_condition_1 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (q : Fin (r + 1) → PadicComplexValuation ι) δ, ContainsSpecialLinear_1 p q → has_hilbert_growth (map_aeval_eq_zero_of_ker_le p q) r δ →
  (∀ g ∉ p, ∃ w : PadicComplexValuation (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = projection_inverse_identities p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, ReductionCompatible ν c → ∃! m, measure_valuation_compatibility p q ν δ m
def ideal_transport_properties : Prop := uniform_analytic_principle fun ι _ p r => ∀ τ, RelationTerm (transport_ideal τ p) r ∧ (∀ g : PadicComplexValuation ι, map (τ : ℂ →+* ℂ) g ∈ transport_ideal τ p ↔ g ∈ p) ∧ period_solution_locus (transport_ideal τ p) = (τ ∘ ·) '' period_solution_locus p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) δ, (ContainsSpecialLinear_1 p s → ContainsSpecialLinear_1 (transport_ideal τ p) (exists_ring_maps_with_nilpotent_images τ s)) ∧ (has_hilbert_growth (map_aeval_eq_zero_of_ker_le p s) r δ → has_hilbert_growth (map_aeval_eq_zero_of_ker_le (transport_ideal τ p) (exists_ring_maps_with_nilpotent_images τ s)) r δ)
def even_theta_relations_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → PadicComplexValuation ι) (p I : Ideal (PadicComplexValuation ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, is_admissible_height_set {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def weighted_degree_sequence_condition : Prop := ∀ (A : ConjugateIntegralOrder) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (PadicComplexValuation ι)) (b : κ → PadicComplexValuation ι) (s : κ' → PadicComplexValuation ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (map_aeval_eq_zero_of_ker_le p b) (map_aeval_eq_zero_of_ker_le p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def period_comparison_family : Prop := ∀ d (C : PeriodGrowthBounds d), 2 ≤ d → (∀ A : ConjugateIntegralOrder, ∃ c, ∀ x ∈ period_solution_locus C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * transfer_derivation_bounds A C x| ≤ c) ∧
    (transfer_derivation_bounds A C x = 0 ↔ C.FermionicVacuumRelations x)) ∧ (∃ c, ∀ x ∈ period_solution_locus C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * transfer_invariant_valuation_predicate C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (PadicComplexValuation ι)) (s : C.κ → PadicComplexValuation ι), p.IsPrime → Set.MapsTo (ev s) (period_solution_locus p) (period_solution_locus C.J) → Finite ι →
    Sub (map_aeval_eq_zero_of_ker_le p s ^ d) (map_aeval_eq_zero_of_ker_le p fun k => bind₁ s (C.F k))
def modular_matrix_condition_4 : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : ConjugateIntegralOrder) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (PadicComplexValuation ι)) (s : κ → PadicComplexValuation ι) (l : Fin 2 → PadicComplexValuation ι) (u v : ℕ) (η H : ℝ),
  RelationTerm p r → ContainsSpecialLinear_1 p s → l 0 ∉ p → 0 < u → 0 < v → Sub (map_aeval_eq_zero_of_ker_le p l ^ v) (map_aeval_eq_zero_of_ker_le p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def exponent_relation_of_polynomial_vanishing : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def signed_level_compact_cover_criterion : Prop := ∀ (ι : Type) (p : Ideal (PadicComplexValuation ι)) (ρ k J : ℕ) (β : Fin ρ → PadicComplexValuation ι) (ψ : bounded_correction_condition ι) (x y : Fin ρ → ι → ℂ) (τ : ProductFieldAutomorphism),
  (∀ i, x i ∈ period_solution_locus p ∧ y i ∈ period_solution_locus p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(map_aeval_eq_zero_of_ker_le p (Sum.elim ψ.a ψ.b) ^ J * map_aeval_eq_zero_of_ker_le p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let transfer_definable_iff_from_distinguished_model := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + transfer_definable_iff_from_distinguished_model x + transfer_definable_iff_from_distinguished_model y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def number_field_absolute_value_condition_81 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (A : ConjugateIntegralOrder) (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) n (ψ : Fin n → bounded_correction_condition ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), ContainsSpecialLinear_1 p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (map_aeval_eq_zero_of_ker_le p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (map_aeval_eq_zero_of_ker_le p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → PadicComplexValuation ι) (g : PadicComplexValuation ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → ProductFieldAutomorphism → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ period_solution_locus p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def general_type_finite_sup_condition : Prop := uniform_analytic_principle fun ι _ p r => ∀ (A : ConjugateIntegralOrder) (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) η η' m m' (ψ : ℕ → bounded_correction_condition ι) (u v : ℕ → ℕ), ContainsSpecialLinear_1 p s →
  valued_derivation_condition_1 A p s η m → valued_derivation_condition_1 A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (map_aeval_eq_zero_of_ker_le p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (map_aeval_eq_zero_of_ker_le p s ^ u i)) →
    ∃ D : ProductFieldAutomorphism → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def number_field_absolute_value_condition_70 : Prop := uniform_analytic_principle fun ι _ p r => ∀ (A : ConjugateIntegralOrder) (κ : Type) [Fintype κ] (s : κ → PadicComplexValuation ι) (q : Fin (r + 1) → PadicComplexValuation ι) δ ν c (α β : ℝ) (m : NatBoundIndex ι), ContainsSpecialLinear_1 p q →
  has_hilbert_growth (map_aeval_eq_zero_of_ker_le p q) r δ → ReductionCompatible ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, measure_valuation_compatibility (transport_ideal τ p) (exists_ring_maps_with_nilpotent_images τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → valued_derivation_condition_1 A p s (α + β * c) m
def weight_lt_of_boundary_bound {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def padic_complex_absolute_value_hypothesis : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ), 
    (∀ a b t, ∫ z, weight_lt_of_boundary_bound a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, weight_lt_of_boundary_bound a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, weight_lt_of_boundary_bound a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def absolute_value_height_condition : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end Ana_100.A
