import P.IntegralProjectiveFamily_M01751
import P.ContinuityCondition_M08882
import P.ModelLiftingPrinciples_M50454

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

section
variable {k d : ℕ}

def alg_hom_eq_of_separable_pow {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : PairedCoordinateIndices k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def laurent_subalgebra_condition (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def ProperFlatModel (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def Dua_100 (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def homogeneous_system_of_integral_extension (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def sum_100 (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x (h a) * x (h a')).det

def pair_decomposition_condition (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), Dua_100 φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, sum_100 φ b T = c * D.eval T

def QuadraticAlgebraPresentation (φ f : A) (u : GaloisEquivariantPlaneData k d) : Prop :=
  laurent_series_condition k φ.1 ∧ laurent_series_condition (k + 1) f.1 ∧ alg_hom_eq_of_separable_pow u.1 φ f = 0 ∧ pair_decomposition_condition k φ (monic_of_monic_specializations u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def Bou_101 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : FixedPairDecomposition R g), C.theta_value_entry_nonvanishing →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ laurent_series_condition k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).theta_value_entry_nonvanishing ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def differential_field_hypothesis : Prop := (∀ (g : ℕ) (C : FixedPairDecomposition ℂ g), C.theta_value_entry_nonvanishing → laurent_subalgebra_condition C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  laurent_subalgebra_condition A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, laurent_series_condition j y) ∧
  (γ = 0 → ∃ T, laurent_series_condition 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    laurent_subalgebra_condition A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', ProperFlatModel A B ∧ A ≤ B ∧ laurent_subalgebra_condition B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def differential_field_condition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), laurent_subalgebra_condition A γ → 0 < k → laurent_series_condition k φ.1 →
  laurent_series_condition (k + 1) f.1 → (∃ b : Fin k → A, Dua_100 φ b) ∧ (∃! c : PairedCoordinateIndices k → ℂ, alg_hom_eq_of_separable_pow c φ f = 0) ∧
  (∀ T, (homogeneous_system_of_integral_extension φ T).Finite) ∧ ∀ (d : ℕ) (u : GaloisEquivariantPlaneData k d), alg_hom_eq_of_separable_pow u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (homogeneous_system_of_integral_extension φ T) ((u.F T).rootSet ℂ))

def laurent_subalgebra_monic_polynomial_condition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), laurent_subalgebra_condition A γ → 0 < k → laurent_series_condition k φ.1 →
  laurent_series_condition (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ pair_decomposition_condition k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    sum_100 φ h T = M.det.eval T ^ 2 * sum_100 φ b T) ∧
  (∀ D (b : Fin k → A), pair_decomposition_condition k φ D → Dua_100 φ b → ∃ c ≠ (0 : ℂ), ∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → sum_100 φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), laurent_subalgebra_condition B γ' → D.Monic → D'.Monic → pair_decomposition_condition k φ D →
    pair_decomposition_condition k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def submodule_fg_of_finite_dimensional_containment : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : FixedPairDecomposition R g) (φ : R⸨X⸩), C.theta_value_entry_nonvanishing → 0 < k → φ ∈ C.ring →
  laurent_series_condition k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → Dua_100 φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def monomial_coefficient_condition : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  laurent_subalgebra_condition A γ → laurent_series_condition k φ.1 → laurent_series_condition (k + 1) f.1 → (∀ a : Fin k, laurent_series_condition (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (homogeneous_system_of_integral_extension φ T).ncard = k → sum_100 φ h T = c * D.eval T

def quadratic_algebra_presentation_under_embedding : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : FixedPairDecomposition R g)
  (φ f : R⸨X⸩), C.theta_value_entry_nonvanishing → φ ∈ C.ring → f ∈ C.ring → laurent_series_condition k φ → laurent_series_condition (k + 1) f → ∃ (e : PairedCoordinateIndices k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : GaloisEquivariantPlaneData k d, QuadraticAlgebraPresentation φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * monic_of_monic_specializations u.2

def differential_extension_condition_5 : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : FixedPairDecomposition R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.theta_value_entry_nonvanishing → φ ∈ C.ring → f ∈ C.ring → laurent_series_condition k φ → laurent_series_condition (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : GaloisEquivariantPlaneData k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → QuadraticAlgebraPresentation φ' f' u → ∀ T,
      (u.F T).Separable → sum_100 φ' h' T = (monic_of_monic_specializations u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ homogeneous_system_of_integral_extension φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def witt_homogeneous_certificate : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → FixedPairDecomposition ℂ g),
  (∀ p, (C p).theta_value_entry_nonvanishing ∧ (C p).card_mul_error_le = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : FixedPairDecomposition S g, C₀.theta_value_entry_nonvanishing ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def differential_extension_condition_3 : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → FixedPairDecomposition ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).theta_value_entry_nonvanishing ∧ (C p).card_mul_error_le = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → GaloisEquivariantPlaneData k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (monic_of_monic_specializations (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, QuadraticAlgebraPresentation φ f v ↔ v = u p

def GradedScalingLift : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : GaloisEquivariantPlaneData k d), κ ≠ 0 → 0 < k →
  ((monic_of_monic_specializations (u.eval_weighted_homogeneous_scale κ).2).Separable ↔ (monic_of_monic_specializations u.2).Separable) ∧ ((u.eval_weighted_homogeneous_scale κ).RelatedMatrixImages ↔ u.RelatedMatrixImages) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), laurent_series_condition k φ.1 → laurent_series_condition (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → QuadraticAlgebraPresentation φ' f' u → QuadraticAlgebraPresentation φ f (u.eval_weighted_homogeneous_scale κ)

def exists_bounded_integer_arrays {k d : ℕ} (u : GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 1) ℂ) : BoundaryClosedFlags (ℂ × ℂ) 1 := ⟨u.has_100 univ, fun z _ => z.1, Δ⟩

def number_field_subfield_condition : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : GaloisEquivariantPlaneData k d), laurent_subalgebra_condition B γ → 0 < k →
  laurent_series_condition k φ.1 → laurent_series_condition (k + 1) f.1 → alg_hom_eq_of_separable_pow u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (exists_bounded_integer_arrays u Δ).radial_contraction_condition ∧ (exists_bounded_integer_arrays u Δ).finrank_adjoin_le_card_of_galois_labels = k ∧
    (∀ z ∈ u.has_100 univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.has_100 univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.has_100 univ, h z = x z y) ↔
      (exists_bounded_integer_arrays u Δ).is_differentiable_function h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.has_100 (ball β r), ‖h z‖ ≤ M

def differential_extension_condition_6 : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : GaloisEquivariantPlaneData k d) (D : ℂ[X]) (β : ℂ), laurent_subalgebra_condition B γ →
  0 < k → laurent_series_condition k φ.1 → laurent_series_condition (k + 1) f.1 → alg_hom_eq_of_separable_pow u.1 φ f = 0 → IsIntegrallyClosed B → pair_decomposition_condition k φ D →
  u.analytic_order_condition_2 β (homogeneous_system_of_integral_extension φ β).ncard ∧ D.rootMultiplicity β + (homogeneous_system_of_integral_extension φ β).ncard = k ∧ ∀ x ∈ homogeneous_system_of_integral_extension φ β, ∀ x' ∈ homogeneous_system_of_integral_extension φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.has_100 (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.has_100 (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.has_100 (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def laurent_algebra_prime_power_window_criterion : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : GaloisEquivariantPlaneData k d), laurent_subalgebra_condition A γ → 0 < k →
  QuadraticAlgebraPresentation φ f u → (u.RelatedMatrixImages ↔ IsIntegrallyClosed A) ∧ ((monic_of_monic_specializations u.2).Separable → u.Num_100) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (homogeneous_system_of_integral_extension φ β).ncard + 1) → u.Num_100)

def root_relation_place_condition : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def point_satisfies_system : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), Dua_100 φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((homogeneous_system_of_integral_extension φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def differential_field_condition_3 : Prop := ∀ (g k : ℕ) (C : FixedPairDecomposition ℂ g), C.theta_value_entry_nonvanishing → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, laurent_series_condition k φ.1 ∧ ∀ β, k ≤ (homogeneous_system_of_integral_extension φ β).ncard + 1

def derivation_extension_condition : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def relative_characters (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def torus_action_condition : Prop := ∀ (g k : ℕ) (C : FixedPairDecomposition ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.theta_value_entry_nonvanishing → ProperFlatModel C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (relative_characters C.ring B)

def SmoothHomogeneousFamily {g k d : ℕ} (C : ℂ → FixedPairDecomposition ℂ g) (a : Fin k → ℂ) (u : ℂ → GaloisEquivariantPlaneData k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).card_mul_error_le = (C 0).card_mul_error_le ∧
    (C s).theta_value_entry_nonvanishing ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → QuadraticAlgebraPresentation φ f (u s)

def Fra_100 : Prop := ∀ (g k d : ℕ) (C : ℂ → FixedPairDecomposition ℂ g) (a : Fin k → ℂ) (u : ℂ → GaloisEquivariantPlaneData k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → SmoothHomogeneousFamily C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), GaloisEquivariantPlaneData.IntegralDifferentialBasis u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def CompactDomainData : Prop := ∀ (g k d : ℕ) (C : ℂ → FixedPairDecomposition ℂ g) (a : Fin k → ℂ) (u : ℂ → GaloisEquivariantPlaneData k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → SmoothHomogeneousFamily C a u → ProperFlatModel (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (relative_characters (C 0).ring B)) → GaloisEquivariantPlaneData.analytic_curve_condition_1 u → (C 0).CoprimeTripleSequence

def derivation_extension_condition_1 : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → FixedPairDecomposition ℂ g) (a : Fin k → ℂ) (y : ℂ → GaloisEquivariantPlaneData k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → IntegralProjectiveFamily C N e C' → ¬ (C' 0).CoprimeTripleSequence → (∀ s, (C s).theta_value_entry_nonvanishing ∧ (y s).Num_100 ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → QuadraticAlgebraPresentation φ f (y s)) →
  ∃ u, GaloisEquivariantPlaneData.IntegralProjectiveFamily y N (-e) u ∧ ¬ GaloisEquivariantPlaneData.analytic_curve_condition_1 u ∧ ((u 0).RelatedMatrixImages ↔ IsIntegrallyClosed (C' 0).ring)

def derivation_restriction_condition : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : FixedPairDecomposition R g),
  C.theta_value_entry_nonvanishing → C.Smooth_1 → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : GaloisEquivariantPlaneData k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → QuadraticAlgebraPresentation φ f u → u.Num_100

structure ArithmeticProductHypotheses : Prop where
  polynomial_count_condition : Count_1.continuous_differential_condition_26
  differential_matrix_condition_2 : Count_1.continuous_derivative_condition

def intermediate_derivation_condition_1 : Prop := Bou_101 → differential_field_hypothesis

def intermediate_derivation_extension : Prop := differential_field_hypothesis → differential_field_condition → laurent_subalgebra_monic_polynomial_condition

def integral_ideal_condition_of_interpolation : Prop := Bou_101 → submodule_fg_of_finite_dimensional_containment

def intermediate_derivation_condition : Prop := differential_field_condition → laurent_subalgebra_monic_polynomial_condition → monomial_coefficient_condition

def intermediate_derivation_restriction : Prop := Bou_101 → differential_field_hypothesis → differential_field_condition → laurent_subalgebra_monic_polynomial_condition → submodule_fg_of_finite_dimensional_containment → monomial_coefficient_condition → quadratic_algebra_presentation_under_embedding

def intermediate_derivation_basis : Prop := Bou_101 → differential_field_hypothesis → differential_field_condition → laurent_subalgebra_monic_polynomial_condition → submodule_fg_of_finite_dimensional_containment → monomial_coefficient_condition → differential_extension_condition_5

def jacobian_polynomial_relation_condition : Prop := Bou_101 → witt_homogeneous_certificate

def intermediate_derivation_independence : Prop := Bou_101 → differential_field_hypothesis → differential_field_condition → laurent_subalgebra_monic_polynomial_condition → quadratic_algebra_presentation_under_embedding → witt_homogeneous_certificate → differential_extension_condition_3

def jacobian_polynomial_family_condition : Prop := EquivariantRadialContraction → differential_field_condition → number_field_subfield_condition

def differential_extension_of_arithmetic_product : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → analytic_order_by_discriminant_vanishing → differential_field_condition → laurent_subalgebra_monic_polynomial_condition → number_field_subfield_condition → differential_extension_condition_6

def intermediate_differential_of_field_hypotheses : Prop := differential_field_hypothesis → laurent_subalgebra_monic_polynomial_condition → differential_extension_condition_6 → laurent_algebra_prime_power_window_criterion

def intermediate_derivation_bound : Prop := Bou_101 → differential_field_hypothesis → differential_field_condition → root_relation_place_condition → point_satisfies_system → differential_field_condition_3

def intermediate_field_derivation_condition_3 : Prop := Bou_101 → differential_field_hypothesis → differential_field_condition → laurent_subalgebra_monic_polynomial_condition → torus_action_condition

def number_field_valuation_comparison_2 : Prop := Bou_101 → differential_field_hypothesis → differential_field_condition → laurent_subalgebra_monic_polynomial_condition → differential_extension_condition_5 → witt_homogeneous_certificate → Fra_100

def intermediate_differential_condition : Prop := Bou_101 → differential_field_hypothesis → laurent_subalgebra_monic_polynomial_condition → differential_extension_condition_6 → derivation_extension_condition → Fra_100 → CompactDomainData

def differential_span_condition : Prop := Bou_101 → differential_field_hypothesis → differential_extension_condition_3 → GradedScalingLift → laurent_algebra_prime_power_window_criterion → torus_action_condition → CompactDomainData → derivation_extension_condition_1

def derivation_compatibility_condition : Prop := Bou_101 → differential_field_hypothesis → laurent_subalgebra_monic_polynomial_condition → quadratic_algebra_presentation_under_embedding → differential_extension_condition_3 → laurent_algebra_prime_power_window_criterion →
    differential_field_condition_3 → derivation_restriction_condition

def field_derivation_compatibility : Prop := Bou_101 → differential_field_hypothesis → differential_extension_condition_3 → derivation_extension_condition_1 → derivation_restriction_condition → continuity_condition_2 →
    projective_family_differential_condition

structure ModelLiftingPrinciples : Prop where
  bounded_height_interpolation : Bou_101
  finite_coordinate_condition_8 : differential_field_condition
  unit_action : GradedScalingLift
  avoid : root_relation_place_condition
  degenerate : point_satisfies_system
  submodule_condition_1 : derivation_extension_condition
  field_differential_condition : intermediate_derivation_condition_1
  differential_condition_2 : intermediate_derivation_extension
  lattice : integral_ideal_condition_of_interpolation
  leading : intermediate_derivation_condition
  differential_field_condition_7 : intermediate_derivation_restriction
  intermediate_field_differential_condition_6 : intermediate_derivation_basis
  family : jacobian_polynomial_relation_condition
  differential_extension_1 : intermediate_derivation_independence
  period_generator_1 : jacobian_polynomial_family_condition
  intermediate_field_differential_condition : differential_extension_of_arithmetic_product
  intermediate_field_differential_condition_2 : intermediate_differential_of_field_hypotheses
  differential_condition_1 : intermediate_derivation_bound
  valuation_growth_of_transcendental : intermediate_field_derivation_condition_3
  frames : number_field_valuation_comparison_2
  filtered_independent_frame : intermediate_differential_condition
  intermediate_field_differentiability : differential_span_condition
  differential_compatibility_2 : derivation_compatibility_condition
  continuous_ring_of_finite_data : field_derivation_compatibility

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (e : ArithmeticProductHypotheses) (b : analytic_order_by_discriminant_vanishing) (t : continuity_condition_2) :
    projective_family_differential_condition := by
  have field_differential_condition := s.field_differential_condition s.bounded_height_interpolation
  have differential_condition_2 := s.differential_condition_2 field_differential_condition s.finite_coordinate_condition_8
  have lattice := s.lattice s.bounded_height_interpolation
  have leading := s.leading s.finite_coordinate_condition_8 differential_condition_2
  have differential_field_condition_7 := s.differential_field_condition_7 s.bounded_height_interpolation field_differential_condition s.finite_coordinate_condition_8 differential_condition_2 lattice leading
  have intermediate_field_differential_condition_6 := s.intermediate_field_differential_condition_6 s.bounded_height_interpolation field_differential_condition s.finite_coordinate_condition_8 differential_condition_2 lattice leading
  have family := s.family s.bounded_height_interpolation
  have differential_extension_1 := s.differential_extension_1 s.bounded_height_interpolation field_differential_condition s.finite_coordinate_condition_8 differential_condition_2 differential_field_condition_7 family
  have period_generator_1 := s.period_generator_1 l s.finite_coordinate_condition_8
  have intermediate_field_differential_condition := s.intermediate_field_differential_condition l e b s.finite_coordinate_condition_8 differential_condition_2 period_generator_1
  have intermediate_field_differential_condition_2 := s.intermediate_field_differential_condition_2 field_differential_condition differential_condition_2 intermediate_field_differential_condition
  have differential_condition_1 := s.differential_condition_1 s.bounded_height_interpolation field_differential_condition s.finite_coordinate_condition_8 s.avoid s.degenerate
  have valuation_growth_of_transcendental := s.valuation_growth_of_transcendental s.bounded_height_interpolation field_differential_condition s.finite_coordinate_condition_8 differential_condition_2
  have frames := s.frames s.bounded_height_interpolation field_differential_condition s.finite_coordinate_condition_8 differential_condition_2 intermediate_field_differential_condition_6 family
  have filtered_independent_frame := s.filtered_independent_frame s.bounded_height_interpolation field_differential_condition differential_condition_2 intermediate_field_differential_condition s.submodule_condition_1 frames
  have intermediate_field_differentiability := s.intermediate_field_differentiability s.bounded_height_interpolation field_differential_condition differential_extension_1 s.unit_action intermediate_field_differential_condition_2 valuation_growth_of_transcendental filtered_independent_frame
  have differential_compatibility_2 := s.differential_compatibility_2 s.bounded_height_interpolation field_differential_condition differential_condition_2 differential_field_condition_7 differential_extension_1 intermediate_field_differential_condition_2 differential_condition_1
  have continuous_ring_of_finite_data := s.continuous_ring_of_finite_data s.bounded_height_interpolation field_differential_condition differential_extension_1 intermediate_field_differentiability differential_compatibility_2 t
  exact continuous_ring_of_finite_data

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
