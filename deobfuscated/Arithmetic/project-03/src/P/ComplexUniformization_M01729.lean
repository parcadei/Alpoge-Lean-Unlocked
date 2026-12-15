import P.Isomorphic_M48523

namespace NumberFieldEmbeddings_1

open Matrix Eff_100 NumberField CategoryTheory AlgebraicGeometry

abbrev arithmetic_scheme_data : Type := ∀ N : ℕ+, ZMod N

abbrev polynomial_map_family_condition (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure IsPolarizationOfExponent (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def complex_structure_condition (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : integral_matrix_subring j →+ ℤ, ∃ b : integral_matrix_subring j, ∀ a : integral_matrix_subring j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def matrix_correspondence (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def mat_104 (r r' : Matrix κ κ arithmetic_scheme_data) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def integral_matrix_pair_condition (r : Matrix κ κ arithmetic_scheme_data) (c : arithmetic_scheme_data) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def representation_character_compatibility (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ arithmetic_scheme_data) (χ : G →* arithmetic_scheme_data) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ integral_matrix_pair_condition (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → integral_matrix_pair_condition (ρ s) (χ s) E E

end

def equivariant_character_condition {K : Equ_100} (χ : compatible_group_actions K →* arithmetic_scheme_data) : Prop :=
  ∀ (s : compatible_group_actions K) (N : ℕ+) (ζ : Alg_100), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure Com_100 {K : Equ_100} (A : Abe_100 K) (e : Alg_100 →+* ℂ) (g : ℕ) where
  exists_chart_for_parameter_fiber : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, exists_chart_for_parameter_fiber)
  exp : (Fin g → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))
  period : Matrix (Fin g) (polynomial_map_family_condition g) ℂ
  complex : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ
  torsion : (polynomial_map_family_condition g → ℚ) →+ TranslatedThresholdFamily A
  law : compatible_group_actions K →* Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) arithmetic_scheme_data
  dim_eq : dim A = g
  exp_parameter_spec : AbelianUniformizationCondition parameter exp
  flat_graded_frame : FlatGradedFrame period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : polynomial_map_family_condition g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, WittCoordinateLift.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  exponent_comparison : ∀ (s : compatible_group_actions K) (N : ℕ+) (m m' : polynomial_map_family_condition g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def complex_uniformization_condition : Prop := ∀ (K : Equ_100) [NumberField K], (∃ χ : compatible_group_actions K →* arithmetic_scheme_data, equivariant_character_condition χ) ∧
  ∀ (A : Abe_100 K) (e : Alg_100 →+* ℂ), Nonempty (Com_100 A e (dim A)) ∧ ∀ g (F : Com_100 A e g) (N : ℕ+),
    ∃ Z : Finset Alg_100, ∀ s : compatible_group_actions K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def arithmetic_geometry_condition : Prop := ∀ (K : Equ_100) [NumberField K] (A B : Abe_100 K) (e : Alg_100 →+* ℂ) (g : ℕ) (F : Com_100 A e g)
  (F' : Com_100 B e g) (a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ), matrix_correspondence F.complex F'.complex a →
    (∀ s, ∃ a', matrix_correspondence F.complex F'.complex a' ∧ mat_104 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, mat_104 (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def arithmetic_scheme_condition_4 : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (e : Alg_100 →+* ℂ) (g : ℕ) (F : Com_100 A e g) χ,
  equivariant_character_condition χ → ∀ E k, IsPolarizationOfExponent F.complex E k → representation_character_compatibility F.complex F.law χ E

def arithmetic_point_condition_1 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (integral_matrix_subring j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → complex_structure_condition j t.factorial → (∀ s, IsPolarizationOfExponent j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : integral_matrix_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → integral_matrix_subring j),
    IsPolarizationOfExponent j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def arithmetic_morphism_condition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ arithmetic_scheme_data) (χ : G →* arithmetic_scheme_data) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → complex_structure_condition j t.factorial → IsPolarizationOfExponent j E t.factorial → representation_character_compatibility j ρ χ E →
  (∀ s a, matrix_correspondence j j a → ∃ a', matrix_correspondence j j a' ∧ mat_104 (ρ s) (ρ s) a a') →
  ∃ E', IsPolarizationOfExponent j E' (H t).factorial ∧ ∀ s, integral_matrix_pair_condition (ρ s) (χ s) E' E'

def computable_bound_for_finite_monoid_homs : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : Equ_100) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (compatible_group_actions K →* G), S.card ≤ B n ∧ ∀ ρ : compatible_group_actions K →* G,
    (∃ Z : Finset Alg_100, ∀ s : compatible_group_actions K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w) (s : compatible_group_actions K), n < E.p → padic_automorphism_condition E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end NumberFieldEmbeddings_1
