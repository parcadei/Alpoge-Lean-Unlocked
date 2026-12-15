import P.InvariantSiegelFamily_M33622

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix MvPowerSeries RankedValueSpace
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev differential_lie_comparison_reindex (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def ring_hom_condition_1 (η : R →+* S) : Prop := ∃ f : R ⧸ differential_lie_comparison_reindex p R →+* S ⧸ differential_lie_comparison_reindex p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def FourierJacobiConditions (W : Type) [CommRing W] : Prop := p.Prime ∧ comm_ring_condition p W ∧ (differential_lie_comparison_reindex p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def action_order_condition (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  comm_ring_condition p S ∧ (differential_lie_comparison_reindex p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ ring_hom_condition_1 p i
structure RingExtensionWithParameters (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : comm_ring_condition p S
  exists_unique_adic_variable_lift : ring_hom_condition_1 p (MvPolynomial.eval₂Hom j t)
attribute [instance] RingExtensionWithParameters.ring
variable {p} {m : ℕ} (U V : RingExtensionWithParameters p W m)
def SurjectiveParabolicLieEndomorphism (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def RingExtensionWithParameters.FilteredRationalSection : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def RingExtensionWithParameters.polynomial_ideal_point_set_condition (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev RingExtensionWithParameters.auxiliary_matrix_minor : Prop := (differential_lie_comparison_reindex p U.S).IsPrime
def RingExtensionWithParameters.determinant_product_equations (z : U.S →+* W) (θ : U.S →+* BasePointFreeForms m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def TupleClosureAxioms (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* BasePointFreeForms m W) (β : B →+* Q) (F : V.S →+* Q), U.determinant_product_equations z (r.comp θ) ∧ IsSaturated_1 p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def uniform_coordinate_property (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, RingExtensionWithParameters p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : RingExtensionWithParameters p W m), FourierJacobiConditions p W → Q p U
def ring_map_test_condition (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → comm_ring_condition p S → ring_hom_condition_1 p η → Q p η A

def polynomial_integrality_principle : Prop := ring_map_test_condition fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def uni_109 : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ differential_lie_comparison_reindex p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), comm_ring_condition p B ∧ Function.Surjective q ∧ RingHom.ker q = differential_lie_comparison_reindex p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def bounded_presentation_embedding : Prop := ring_map_test_condition fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), comm_ring_condition p B ∧ ring_hom_condition_1 p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (differential_lie_comparison_reindex p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def mv_polynomial_integrality_condition_1 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def analytic_polynomial_family_condition_2 : Prop := uniform_coordinate_property fun p W _ m U => IsNoetherianRing U.S ∧ (differential_lie_comparison_reindex p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.FilteredRationalSection, 𝔪 = (differential_lie_comparison_reindex p W).comap z) ∧ U.polynomial_ideal_point_set_condition Set.univ ∧
  (∀ h, ∃ (V : RingExtensionWithParameters p W m) (π : U.S →+* V.S), SurjectiveParabolicLieEndomorphism U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (differential_lie_comparison_reindex p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def ratio_multiplier_analytic_polynomial_condition : Prop := uniform_coordinate_property fun p _ _ _ U => ∀ z ∈ U.FilteredRationalSection, (∃! θ, U.determinant_product_equations z θ) ∧ ∀ θ, U.determinant_product_equations z θ → ∀ r h,
  θ r ∈ span {(p : BasePointFreeForms _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def mv_polynomial_integrality : Prop := uniform_coordinate_property fun p _ _ m U => (∀ V π, SurjectiveParabolicLieEndomorphism U V π → ring_hom_condition_1 p π) ∧ ∃ d : Fin m → DualDerivationBasis U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : DualDerivationBasis T), IsHausdorff (differential_lie_comparison_reindex p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → ring_hom_condition_1 p (MvPolynomial.eval₂Hom U.j τ)
def translation_integral_polynomial_condition : Prop := uniform_coordinate_property fun p W _ _ U => (∀ 𝒪, U.polynomial_ideal_point_set_condition 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, SurjectiveParabolicLieEndomorphism U V π → (∀ 𝒪, U.polynomial_ideal_point_set_condition 𝒪 → V.polynomial_ideal_point_set_condition {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.auxiliary_matrix_minor → U.polynomial_ideal_point_set_condition ((·.comp π) '' 𝒪) → V.polynomial_ideal_point_set_condition 𝒪) ∧
    (U.auxiliary_matrix_minor → Nontrivial V.S → IsSaturated_1 p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.FilteredRationalSection, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def projective_box_power_comparison : Prop := uniform_coordinate_property fun p W _ m U => U.auxiliary_matrix_minor → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : RingExtensionWithParameters p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ SurjectiveParabolicLieEndomorphism U V π ∧ ∀ z ∈ U.FilteredRationalSection, IsUnit (z h) → ∀ θ u, U.determinant_product_equations z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* BasePointFreeForms m W, θ'.comp π = θ ∧ θ' y = u
def scalar_extension_hypothesis : Prop := uniform_coordinate_property fun p W _ _ U => ∀ V π u, SurjectiveParabolicLieEndomorphism U V π → U.auxiliary_matrix_minor → Nontrivial V.S →
  ((∀ z ∈ V.FilteredRationalSection, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.FilteredRationalSection, TupleClosureAxioms π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.FilteredRationalSection, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.FilteredRationalSection, TupleClosureAxioms π z {u}) → u ∈ π.range)
def irreducibility_polynomial_measure_condition : Prop := uniform_coordinate_property fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (differential_lie_comparison_reindex p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.FilteredRationalSection, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def theta_integrality_condition : Prop := (ring_map_test_condition fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), action_order_condition p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (differential_lie_comparison_reindex p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), action_order_condition p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (differential_lie_comparison_reindex p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → action_order_condition p φ φ (RingHom.id O) → action_order_condition p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), action_order_condition p ψ χ γ → action_order_condition p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev zero_free_polydisc_iff_ring_bifiltration (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def polynomial_integrality_condition : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (zero_free_polydisc_iff_ring_bifiltration k (.C c))) = zero_free_polydisc_iff_ring_bifiltration k (.C c)) ∧
    ∀ u, ρ u ∈ (zero_free_polydisc_iff_ring_bifiltration k).range ↔ ((algebraMap _ K).comp (zero_free_polydisc_iff_ring_bifiltration k)).IsIntegralElem u
def integral_specialization_condition : Prop := padic_representation_condition fun {p} e r _ => ∀ m (U V : RingExtensionWithParameters p e.W m) π, SurjectiveParabolicLieEndomorphism U V π → U.auxiliary_matrix_minor → Nontrivial V.S → ∀ z ∈ U.FilteredRationalSection,
  ∃ (f : U.S →+* BasePointFreeForms 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def integral_transform_condition (g : transform_compatible n A) : Prop := ProductFieldAutomorphism H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ growth_subalgebra.G H ⊤ (⊤ : Subring F)
abbrev val_166 (k : ℕ) : transform_compatible n A → transform_compatible n A → Prop := growth_subalgebra.coordinate_integrality_condition_1 (span {(p : A) ^ k})
def satisfies_polynomial_system : Set (transform_compatible n W) := {g | g ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) ⊤ ∧ g.map σ = g}
def integral_exponent_matrix (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : transform_compatible n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def PeriodPairCorrespondence (N : ℕ) : Set (transform_compatible n W) := {x | ∃ ν, ∃ g ∈ satisfies_polynomial_system H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = integral_exponent_matrix p H μ N ν W * g}
def AuxiliaryHypotheses (π : transform_compatible n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def bounded_linear_family (π : transform_compatible n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def WeightFiltrationSplitting (k : ℕ) (G : transform_compatible n A) : Prop := ∃ u, valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u ∧ val_166 p k u 1 ∧ G = bounded_bilinear_relation_complexity p H μ A * u
structure CompatibleRingLift (k : ℕ) (a : ScaledLaurentMonomialData n m R) (U : RingExtensionWithParameters p W m) where
  x : R →+* U.S
  c : ScaledLaurentMonomialData n m U.S
  e : transform_compatible n U.S
  matrix_lattice_of_coprime_level : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.AffineRelationSystem p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ WeightFiltrationSplitting p H μ k c.G
  fr : integral_transform_condition H e ∧ RingBifiltration H μ e ∧ (∀ d, differential_transform_compatible H a c d x (RingHom.id _) e) ∧ ∃ G, ControlledFiberMap p H a c.φ x G ∧ com_120 c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : ScaledLaurentMonomialData n m R} {U J : RingExtensionWithParameters p W m}
structure UniversalFiniteLift (I : CompatibleRingLift p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : SurjectiveParabolicLieEndomorphism U J π ∧ I.x = π.comp x ∧ π.Finite ∧ IsSaturated_1 p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, comm_ring_condition p A → Lift p φ → ControlledFiberMap p H a φ (y.comp x) G → integral_transform_condition H ε → RingBifiltration H μ ε →
    WeightFiltrationSplitting p H μ k G' → com_120 φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ val_166 p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), comm_ring_condition p A → (differential_lie_comparison_reindex p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ satisfies_polynomial_system H μ σ, val_166 p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def CompatibleRingLift.ring_lift_compatible (I : CompatibleRingLift p H μ σ k a U) (I' : CompatibleRingLift p H μ σ k a J) (π : U.S →+* J.S) : Prop := SurjectiveParabolicLieEndomorphism U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def extension_family_condition (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : WeightedLieBasis n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → ScaledLaurentMonomialData n m R →
    RingExtensionWithParameters p W m → Prop) : Prop := differential_family_condition_3 fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : RingExtensionWithParameters p W m), FourierJacobiConditions p W → Lift p σ → Q p H μ σ a U
def growth_group_specialization_invariance : Prop := uniform_paired_coordinate_condition fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : transform_compatible _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  ProductFieldAutomorphism H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ growth_subalgebra.G H ⊤ (⊤ : Subring F) → integral_transform_condition H g
def finite_comparison_of_smooth_adjoin : Prop := uniform_paired_coordinate_condition fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : transform_compatible _ A) (k : ℕ), comm_ring_condition p A → 0 < k →
  valuation_transform_condition H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', valuation_transform_condition H Λ g' ∧ val_166 p k g' g
def integral_polynomial_condition_7 : Prop := extension_family_condition fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (exists_open_root_multiplicity_bound H μ (a.G.map x)) →
    ∃ I : CompatibleRingLift p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : CompatibleRingLift p H μ σ k a U), (∀ V π, SurjectiveParabolicLieEndomorphism U V π → ∃ I', I.ring_lift_compatible I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, comm_ring_condition p A → Lift p φ → ControlledFiberMap p H a φ (z.comp I.x) G → (RingBifiltration H μ G ↔ z.comp I.c.φ = φ.comp z)
def lang_of_even_theta_and_invariance : Prop := uniform_paired_coordinate_condition fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : transform_compatible n A) (k : ℕ), comm_ring_condition p A → Lift p φ →
  valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u → integral_transform_condition H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : transform_compatible n B), comm_ring_condition p B ∧ ring_hom_condition_1 p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) h ∧ val_166 p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      comm_ring_condition p T → Lift p χ → χ.comp y = y.comp φ → valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) ε → val_166 p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ val_166 p k (h.map z) ε
def integral_polynomial_condition_36 : Prop := extension_family_condition fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : CompatibleRingLift p H μ σ 0 a U) k,
  (∀ u : transform_compatible n U.S, I₀.c.G = bounded_bilinear_relation_complexity p H μ U.S * u → integral_transform_condition H u) →
  ∃ (J : RingExtensionWithParameters p W m) (I : CompatibleRingLift p H μ σ k a J) (π : U.S →+* J.S), UniversalFiniteLift I π I₀.x
def integral_polynomial_hypothesis_1 : Prop := extension_family_condition fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : CompatibleRingLift p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, comm_ring_condition p A →
  Lift p φ → ControlledFiberMap p H I.c φ z G → (∃ Z u, wit_100 H μ ⊤ Z ∧ valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u ∧ val_166 p k u 1 ∧ G = bounded_bilinear_relation_complexity p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ PeriodPairCorrespondence p H μ σ N, ∃ G', differential_family_bound p H μ ⊤ G' ∧ com_120 φ G G' (x.map (z.comp U.j))
def integral_evaluation_condition_1 : Prop := differential_family_condition_3 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.AffineRelationSystem p H μ Λ' → (∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) → ControlledFiberMap p H a' a.φ η G' → com_120 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    comm_ring_condition p A → Lift p φ → ControlledFiberMap p H a φ z G₁ → ControlledFiberMap p H a' φ (z.comp η) G₂ → com_120 φ G₁ G₂ (Γ.map z)
def polynomial_descent_of_iterate : Prop := differential_family_condition_3 fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : ScaledLaurentMonomialData n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → transform_compatible n (MvPowerSeries ι A)) Γ', comm_ring_condition p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, RingBifiltration H μ (Γ s) ∧ ∀ d : DualDerivationBasis (MvPowerSeries ι A), (∀ c, d (C c) = 0) → differential_transform_compatible H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def continuous_measure_bound_1 : Prop := embedding_family_condition fun {p} e _ => ∀ N, (∀ Γ : transform_compatible e.s.N e.W, bounded_lattice_pairs_of_mem p e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) N Γ → val_166 p (2 * N + 1) (Γ.map e.valuation_ring_endomorphism) Γ →
    ∃ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃ g, ProductFieldAutomorphism e.H.L g ∧ Γ * bounded_bilinear_relation_complexity p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (transform_compatible e.s.N e.W), ↑s ⊆ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N ∧ ∀ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃! x', x' ∈ s ∧
    ∃ g : transform_compatible e.s.N e.W, IsUnit g ∧ x = g * x'
def filtration_even_theta_condition : Prop := embedding_family_condition fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, action_order_condition p φ φ (RingHom.id O) →
  wit_100 e.H e.μ ⊤ Z → valuation_transform_condition e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) u → val_166 p (4 * N + 1) u 1 → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (bounded_bilinear_relation_complexity p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃ g, ProductFieldAutomorphism e.H.L g ∧
    coordinate_bounds_double_dim φ (bounded_bilinear_relation_complexity p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def analytic_line_restriction : Prop := padic_representation_condition fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : ScaledLaurentMonomialData _ m R) (a' : ScaledLaurentMonomialData _ m R') (U V : RingExtensionWithParameters p e.W m) N
  (I : CompatibleRingLift p e.H e.μ e.valuation_ring_endomorphism (4 * N + 1) a U) (I' : CompatibleRingLift p e.H e.μ e.valuation_ring_endomorphism (4 * N + 1) a V) π, ∀ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* BasePointFreeForms 1 e.W) (F : V.S →+* r.O), a.AffineRelationSystem p e.H e.μ ⊤ → a'.AffineRelationSystem p e.H e.μ ⊤ → I.ring_lift_compatible I' π →
    ProductFieldAutomorphism e.H.L g → RingBifiltration e.H e.μ g → (∀ d, differential_transform_compatible e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → ControlledFiberMap p e.H a' I'.c.φ y G' →
    com_120 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → laurent_series_compatible r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      TupleClosureAxioms π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def integral_polynomial_condition_11 : Prop := embedding_family_condition fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (transform_compatible e.s.N e.W)), ↑S ⊆ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism →
  (∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, val_166 p k g 1 ∨ g ∈ growth_subalgebra.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    AuxiliaryHypotheses e.H π i ∧ (∀ ν (u : e.Wˣ), bounded_linear_family e.H π i ν → e.valuation_ring_endomorphism u = u → val_166 p 1 (h * e.H.exists_uniform_valuation_bound_of_is_algebraic ν u) (e.H.exists_uniform_valuation_bound_of_is_algebraic ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism
def integral_polynomial_hypothesis_2 : Prop := uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : ScaledLaurentMonomialData _ m (BasePointFreeForms m W)), comm_ring_condition p W → c.AffineRelationSystem p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = bounded_bilinear_relation_complexity p H μ _ →
  (∀ i, wit_100 H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end finite_scale_index.period_coordinate_list
