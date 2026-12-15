import P.ExistsRationalIntertwinerOfWeightVanis_M19081

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces_1
open Filter hiding map

namespace ProjectiveVarieties_1

abbrev is_polynomial_map (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev map_111 (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → is_polynomial_map N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def exists_nsmul_mem_lattice_span (I : Ideal (is_polynomial_map N A)) : Ideal (is_polynomial_map N A) where
  carrier := {f | IsSaturated_1 I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, wed_100⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ wed_100)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → is_polynomial_map N A) : Ideal (is_polynomial_map N A) := Ideal.span (Set.range G)

def eval_eq_zero_of_aeval_eq_zero_of_indep {B : Type} [CommRing B] (φ : A →+* B) (G : J → is_polynomial_map N A) : J → is_polynomial_map N B := fun j => map φ (G j)

def power_series_evaluation_condition (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def IntegralDifferentialBasis (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent_1 I φ x

def Val (e : ℕ) (γ : map_111 N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def polynomial_map_family_condition (c : ℕ) (G : J → is_polynomial_map N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), power_series_evaluation_condition (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (row_100 G ι κ) ≠ 0

def polynomial_map_family_bound (c : ℕ) (G : J → is_polynomial_map N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  power_series_evaluation_condition (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : is_polynomial_map N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * row_100 G ι κ) ≠ 0

def polynomial_direction_condition_1 (I : Ideal (is_polynomial_map N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, power_series_evaluation_condition I φ x → ∑ i, l i * x i = 0) → l = 0

def polynomial_family_bounds (n d a b : ℕ) (G : J → is_polynomial_map N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ polynomial_map_family_bound (N - (n + 1)) G ∧
  ∃ e γ, ExponentialIntegrabilityBounds n a b e (gen G) γ

def polynomial_map_family_bounds (n d a b : ℕ) (G : J → is_polynomial_map N A) : Prop := polynomial_family_bounds n d a b G ∧ polynomial_direction_condition_1 (gen G) ∧ linear_form_gluing_mod_ideal (exists_nsmul_mem_lattice_span (gen G)) ∧
  ∀ f ∈ exists_nsmul_mem_lattice_span (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def idempotent_lift_bound {c : ℕ} (G : Fin c → is_polynomial_map N A) (κ : Fin c → Fin N) (j : Fin N) (f : is_polynomial_map N A) : is_polynomial_map N A :=
  row_100 (Fin.cons f G : Fin (c + 1) → is_polynomial_map N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : map_111 N n a A) (G : Fin c → is_polynomial_map N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : is_polynomial_map N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => idempotent_lift_bound G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => idempotent_lift_bound G κ (μ i) (X (S t j))).det) * γ l' S'

def ResidueBasisLifts (G ξ : J → is_polynomial_map N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → is_polynomial_map N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', IsSaturated_1 (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, IsSaturated_1 (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def field_point_condition_3 (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def ideal_degree_count {L : Type} [Field L] (I : Ideal (is_polynomial_map N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def analytic_polynomial_condition_14 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (is_polynomial_map N A)), I ≤ exists_nsmul_mem_lattice_span I ∧ exists_nsmul_mem_lattice_span (exists_nsmul_mem_lattice_span I) = exists_nsmul_mem_lattice_span I ∧
  (∀ I', I ≤ I' → exists_nsmul_mem_lattice_span I ≤ exists_nsmul_mem_lattice_span I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (power_series_evaluation_condition (exists_nsmul_mem_lattice_span I) φ x ↔ power_series_evaluation_condition I φ x) ∧ (power_series_evaluation_condition I φ x → tangent_1 (exists_nsmul_mem_lattice_span I) φ x = tangent_1 I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, power_series_evaluation_condition I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, ExponentialIntegrabilityBounds n a b e (exists_nsmul_mem_lattice_span I) γ ↔ ExponentialIntegrabilityBounds n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (exists_nsmul_mem_lattice_span I).map (map ψ) ≤ exists_nsmul_mem_lattice_span (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (power_series_evaluation_condition (I.map (map ψ)) φ x ↔ power_series_evaluation_condition I (φ.comp ψ) x) ∧
      (power_series_evaluation_condition I (φ.comp ψ) x → tangent_1 (I.map (map ψ)) φ x = tangent_1 I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, ExponentialIntegrabilityBounds n a b e I γ → ExponentialIntegrabilityBounds n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (polynomial_direction_condition_1 I → polynomial_direction_condition_1 (I.map (map ψ))) ∧ ∀ n d a b, IntegralProjectiveFamily n d a b I → IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (I.map (map ψ))))

def polynomial_system_jacobian_and_base_change : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → is_polynomial_map N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (power_series_evaluation_condition (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (power_series_evaluation_condition (gen G) φ x →
    (∀ w, w ∈ tangent_1 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), IntegralDifferentialBasis (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (row_100 G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (row_100 G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ exists_nsmul_mem_lattice_span (gen G), ∀ k, homogeneousComponent k f ∈ exists_nsmul_mem_lattice_span (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → is_polynomial_map N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (row_100 G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) ι κ = map ψ (row_100 G ι κ)) ∧
    (∀ c, (polynomial_map_family_condition c G → polynomial_map_family_condition c (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) ∧ (polynomial_map_family_bound c G → polynomial_map_family_bound c (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G))) ∧
    ∀ n d a b, polynomial_family_bounds n d a b G → polynomial_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)

def analytic_section_coordinate_condition : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (is_polynomial_map N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  exists_nsmul_mem_lattice_span (I.map (map (algebraMap K L))) = (exists_nsmul_mem_lattice_span I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → is_polynomial_map N K) (g : ι → is_polynomial_map N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → is_polynomial_map N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def polynomial_analytic_condition_1 : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (is_polynomial_map N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  exists_nsmul_mem_lattice_span (move g I) = move g (exists_nsmul_mem_lattice_span I) ∧ (∀ (J : Type) (G : J → is_polynomial_map N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (power_series_evaluation_condition (move g I) φ x ↔ power_series_evaluation_condition I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ tangent_1 (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ tangent_1 I φ ((g.val.map φ).mulVec x)) ∧
  (polynomial_direction_condition_1 I → polynomial_direction_condition_1 (move g I)) ∧ (exists_nsmul_mem_lattice_span I = I → linear_form_gluing_mod_ideal I → linear_form_gluing_mod_ideal (move g I))

def integral_projective_family_move_1 : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (is_polynomial_map N A)) (g : GL (Fin N) A),
  (∀ e γ, ExponentialIntegrabilityBounds n a b e I γ → ∃ e' γ', ExponentialIntegrabilityBounds n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, IntegralProjectiveFamily n d a b I → IntegralProjectiveFamily n d a b (move g I)

def polynomial_bounds_under_linear_change : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → is_polynomial_map N A)
  (G' : J' → is_polynomial_map N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (polynomial_map_family_condition c G → polynomial_map_family_condition c G') ∧ (polynomial_map_family_bound c G → polynomial_map_family_bound c G')

def linear_system_solution_quot_size_bound : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → is_polynomial_map N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, idempotent_lift_bound G κ j f = ∑ i, pderiv i f * idempotent_lift_bound G κ j (X i)) ∧ (∀ i, idempotent_lift_bound G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → idempotent_lift_bound G κ j (X i) = if i = j then row_100 G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (idempotent_lift_bound G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) κ j (map ψ f) = map ψ (idempotent_lift_bound G κ j f)

def NormalizedMomentBounds : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → is_polynomial_map N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (row_100 G id κ) ≠ 0 →
  (∀ (f : is_polynomial_map N k) (r : ℕ), ∃ q : is_polynomial_map N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (is_polynomial_map N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def analytic_relation_condition : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → is_polynomial_map N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (row_100 G id κ) ≠ 0 →
    ∃ P : Ideal (is_polynomial_map N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def analytic_polynomial_condition : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → is_polynomial_map N k), polynomial_map_family_bound c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, power_series_evaluation_condition (gen G) φ x → eval₂ φ x f = 0) → IsSaturated_1 (gen G) f)

def projective_polynomial_condition : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → is_polynomial_map N k), polynomial_map_family_condition c G →
  (∀ (ι : Fin (c + 1) → J) κ, IsSaturated_1 (gen G) (row_100 G ι κ)) → polynomial_map_family_bound c G

def analytic_estimate_condition_2 : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → is_polynomial_map N A) (γ : map_111 N n a A),
  polynomial_map_family_bound (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (ExponentialIntegrabilityBounds n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, power_series_evaluation_condition (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def affine_ratio_polynomial_system_condition : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → is_polynomial_map N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ power_series_evaluation_condition (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : is_polynomial_map N A) * (X l : is_polynomial_map N A) ^ e ∈ gen G

def local_section_polynomial_condition_1 : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → is_polynomial_map N A) (d : J → ℕ) (M : κ → ι → is_polynomial_map N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → is_polynomial_map N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    field_point_condition_3 A fun L _ φ => ∀ g : ι → is_polynomial_map N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def IndependentTriple : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → is_polynomial_map N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    field_point_condition_3 A fun _ _ φ => ∀ k, ideal_degree_count (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) k = ideal_degree_count (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G)) k

def uniform_extension_property : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → is_polynomial_map N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : is_polynomial_map N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def ideal_generation_bound {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (is_polynomial_map N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : is_polynomial_map N L, f.IsHomogeneous k → IsSaturated_1 I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → is_polynomial_map N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', IsSaturated_1 I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : is_polynomial_map N L, f.IsHomogeneous k ∧ ∀ l, IsSaturated_1 I (g l - X l ^ e * f)

def analytic_family_hypothesis : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (is_polynomial_map N L)) (l l' : is_polynomial_map N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : is_polynomial_map N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → ideal_generation_bound e I

def EquivariantDomainMap : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → is_polynomial_map N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, field_point_condition_3 A fun _ _ φ => ideal_generation_bound e₀ (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))

def polynomial_bounds_over_fraction_field : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → is_polynomial_map N A), (∀ j, (G j).IsHomogeneous d) →
    field_point_condition_3 A fun _ _ φ => polynomial_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → polynomial_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G)

def analytic_polynomial_hypothesis_6 : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → is_polynomial_map N A), (∀ j, (G j).IsHomogeneous d) →
    field_point_condition_3 A fun _ _ φ => polynomial_map_family_bound c (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → polynomial_map_family_bound c (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G)

def polynomial_family_bounds_over_fraction_field : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → is_polynomial_map N A), (∀ j, (G j).IsHomogeneous d) →
    field_point_condition_3 A fun _ _ φ => polynomial_map_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → polynomial_map_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G)

def analytic_evaluation_property : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → is_polynomial_map N K), polynomial_map_family_bounds n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), polynomial_map_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) ∧ ∀ (G' : J → is_polynomial_map N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → polynomial_map_family_bounds n d a b G'

def finite_witness_for_polynomial_family_bounds : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → is_polynomial_map N E), polynomial_family_bounds n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → is_polynomial_map N A), Function.Injective ι →
    T ⊆ Set.range ι → eval_eq_zero_of_aeval_eq_zero_of_indep ι G = G₀ → polynomial_family_bounds n d a b G

def finite_witness_for_direction_descent : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → is_polynomial_map N E), polynomial_direction_condition_1 (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → is_polynomial_map N A), Function.Injective ι →
    T ⊆ Set.range ι → eval_eq_zero_of_aeval_eq_zero_of_indep ι G = G₀ → polynomial_direction_condition_1 (gen G)

def local_factor_prime_condition : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → is_polynomial_map N E)
  (h_loc_13854 : Fin p → J → is_polynomial_map N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (h_loc_13854 i j).IsHomogeneous d) →
  (∀ v : Fin p → E, ResidueBasisLifts G₀ (∑ i, v i • h_loc_13854 i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → is_polynomial_map N A) (ξ : Fin p → J → is_polynomial_map N A),
    Function.Injective ι → T ⊆ Set.range ι → eval_eq_zero_of_aeval_eq_zero_of_indep ι G = G₀ → (∀ i, eval_eq_zero_of_aeval_eq_zero_of_indep ι (ξ i) = h_loc_13854 i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), ResidueBasisLifts (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (∑ i, v i • eval_eq_zero_of_aeval_eq_zero_of_indep φ (ξ i)) → v = 0

def projective_family_bounds_and_ideal_recovery : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (is_polynomial_map N K))
  (G : J → is_polynomial_map N K), IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → polynomial_map_family_bounds n d a b G ∧ exists_nsmul_mem_lattice_span (gen G) = I

def AnalyticLocalSection : Prop := ∀ (N c : ℕ) (G : Fin c → GeneratedDegreeBound N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (row_100 G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def polynomial_generation_over_subrings : Prop := ∀ (N c : ℕ) (G : Fin c → GeneratedDegreeBound N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : GeneratedDegreeBound N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (row_100 G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : GeneratedDegreeBound N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def analytic_bound_condition : Prop := ∀ (N : ℕ) (P : Ideal (GeneratedDegreeBound N)) (u : GeneratedDegreeBound N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → regular_on_locus {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : GeneratedDegreeBound N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def analytic_polynomial_condition_3 : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → GeneratedDegreeBound N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  polynomial_map_family_bound c G → regular_on_locus (con_100 G) y → (∀ x ∈ con_100 G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ con_100 G,
    ∃ u f : GeneratedDegreeBound N, eval x u ≠ 0 ∧ ∀ z ∈ con_100 G, eval z f = eval z u * y z

def analytic_evaluation_condition_1 : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → GeneratedDegreeBound N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → polynomial_map_family_bound c G → (∀ i, regular_on_locus (con_100 G) (Y i)) →
  (∀ x ∈ con_100 G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → ResidueBasisLifts G ξ

end ProjectiveVarieties_1
