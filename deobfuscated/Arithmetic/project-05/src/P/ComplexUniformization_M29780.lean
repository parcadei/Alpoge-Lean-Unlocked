import P.FlatGradedFrame_M49019

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open Matrix NumberField CategoryTheory AlgebraicGeometry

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

def mat_104 (r r' : Matrix κ κ arithmetic_scheme_data) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def integral_matrix_pair_condition (r : Matrix κ κ arithmetic_scheme_data) (c : arithmetic_scheme_data) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def representation_character_compatibility (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ arithmetic_scheme_data) (χ : G →* arithmetic_scheme_data)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    integral_matrix_pair_condition (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → integral_matrix_pair_condition (ρ s) (χ s) E E

end

def equivariant_character_condition {K : faltings_data} (χ : faltings_field_data K →* arithmetic_scheme_data) : Prop :=
  ∀ (s : faltings_field_data K) (N : ℕ+) (ζ : base_field), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure Com_100 {K : faltings_data} (A : AbelianVariety_2 K) (e : base_field →+* ℂ) (g : ℕ) where
  exists_chart_for_parameter_fiber : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, exists_chart_for_parameter_fiber)
  exp : (Fin g → ℂ) →+ integral_realization_type A (e.comp (algebraMap K base_field))
  period : Matrix (Fin g) (polynomial_map_family_condition g) ℂ
  complex : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ
  torsion : (polynomial_map_family_condition g → ℚ) →+ faltings_model_data A
  law : faltings_field_data K →* Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) arithmetic_scheme_data
  dim_eq : faltings_bound A = g
  exp_parameter_spec : SurjectiveSectionParametrization parameter exp
  flat_graded_frame : FlatGradedFrame period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : polynomial_map_family_condition g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, integral_realization_type.map_abelian_variety_points A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  exponent_comparison : ∀ (s : faltings_field_data K) (N : ℕ+) (m m' : polynomial_map_family_condition g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def complex_uniformization_condition : Prop :=
  ∀ (K : faltings_data) [NumberField K], (∃ χ : faltings_field_data K →* arithmetic_scheme_data, equivariant_character_condition χ) ∧
  ∀ (A : AbelianVariety_2 K) (e : base_field →+* ℂ), Nonempty (Com_100 A e (faltings_bound A)) ∧
    ∀ g (F : Com_100 A e g) (N : ℕ+),
    ∃ Z : Finset base_field, ∀ s : faltings_field_data K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def arithmetic_geometry_condition : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A B : AbelianVariety_2 K) (e : base_field →+* ℂ) (g : ℕ)
  (F : Com_100 A e g)
  (F' : Com_100 B e g) (a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ), matrix_correspondence F.complex F'.complex a →
    (∀ s, ∃ a', matrix_correspondence F.complex F'.complex a' ∧ mat_104 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, mat_104 (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : faltings_model_data A →+ faltings_model_data B),
        (∀ P, (φ P).point_morphism_1 = P.point_morphism_1 ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def arithmetic_scheme_condition_4 : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (e : base_field →+* ℂ) (g : ℕ)
  (F : Com_100 A e g) χ,
  equivariant_character_condition χ → ∀ E k, IsPolarizationOfExponent F.complex E k → representation_character_compatibility F.complex F.law χ E

def arithmetic_point_condition_1 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (integral_matrix_subring j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → complex_structure_condition j t.factorial → (∀ s, IsPolarizationOfExponent j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : integral_matrix_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → integral_matrix_subring j),
    IsPolarizationOfExponent j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def arithmetic_morphism_condition : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ arithmetic_scheme_data) (χ : G →* arithmetic_scheme_data) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → complex_structure_condition j t.factorial → IsPolarizationOfExponent j E t.factorial →
    representation_character_compatibility j ρ χ E →
  (∀ s a, matrix_correspondence j j a → ∃ a', matrix_correspondence j j a' ∧ mat_104 (ρ s) (ρ s) a a') →
  ∃ E', IsPolarizationOfExponent j E' (H t).factorial ∧ ∀ s, integral_matrix_pair_condition (ρ s) (χ s) E' E'

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField

def uniformization_principle (b n : ℕ) (P : ∀ {K : faltings_data} {A : AbelianVariety_2 K} {e g},
    Com_100 A e g → Prop) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (e : base_field →+* ℂ) (g : ℕ)
    (F : Com_100 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition A w) → P F

def lattice_matrix_condition {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  is_period_matrix Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ period_subgroup_locus Ω) ∧ ∀ z ∈ period_subgroup_locus Ω,
    k • N *ᵥ z ∈ Λ

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : padic_galois_group} {A B : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (variety_complexity A) → Γ(A.X.left, U)} {t' : Fin (variety_complexity B) → Γ(B.X.left, U')}
  {u : (Fin (variety_complexity A) → ℂ) →+ dedekind_domain_field_condition_2.complex_realization_1 A e} {u' : (Fin (variety_complexity B) →
    ℂ) →+ dedekind_domain_field_condition_2.complex_realization_1 B e}

theorem lefschetz_map_apply {φ : weierstrass_representation_space A →+ weierstrass_representation_space B} (h : variety_map_condition φ)
    (x : AbelianExponentialMap (U := U) t u)
    (x' : AbelianExponentialMap (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, variety_base_change_add_hom h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := dedekind_domain_field_condition_2.exists_equivariant_algebraic_lift h ⟨U, t, fun σ =>
    finite_index_theorem_1 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => finite_index_theorem_1 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem abelian_exponential_compatibility {V} {s : Fin (variety_complexity A) →
    _} {v : _ →+ dedekind_domain_field_condition_2.complex_realization_1 A e} (x : AbelianExponentialMap (U := U) t u)
    (y : AbelianExponentialMap (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (lefschetz_map_apply (variety_map_id A) x y).imp fun T h z =>
    Eq.trans (variety_base_change.ext ?_) (h z)
  have : induced_scheme_morphism (variety_map_id A) = Limits.pullback.fst _ _ := hom_ext_of_pointwise_eq
    ((base_change_hom_commutes _).trans Limits.pullback.condition.symm) fun P =>
      (lift_comp_induced_morphism _ P).trans (lift_of_relations_fst _ _ _).symm
  change _ = lift_of_relations e rfl (u z) ≫ induced_scheme_morphism (variety_map_id A)
  rw [this, lift_of_relations_fst]

theorem abelian_uniformization_criterion [NumberField K] (x : AbelianExponentialMap (U := U) t u)
    (x' : AbelianExponentialMap (U := U') t' u')
    {T : Matrix (Fin (variety_complexity B)) (Fin (variety_complexity A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : weierstrass_representation_space A →+ weierstrass_representation_space B,
      variety_map_condition φ ∧ ∀ P z, variety_base_change.map_abelian_variety_points A e rfl P = u z →
        variety_base_change.map_abelian_variety_points B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, _, b⟩ := dedekind_domain_field_condition_2.exists_torsion_uniformization A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := dedekind_domain_field_condition_2.exists_torsion_uniformization B hε rfl
  obtain ⟨j, r, -⟩ := b.ana_103
  obtain ⟨j', r', -⟩ := b'.ana_103
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, blo_104⟩ := abelian_exponential_compatibility y x
  obtain ⟨J', hJ'⟩ := abelian_exponential_compatibility x' y'
  obtain ⟨f, hf⟩ : ∃ f : dedekind_domain_field_condition_2.complex_realization_1 A e →+ dedekind_domain_field_condition_2.complex_realization_1 B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    dedekind_domain_field_condition_2.exists_compatible_variety_representation f fun σ s =>
    r.period_matrix_compatibility_1 r' Y.dyadic_quadratic_valuation_bound (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, blo_104, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem eq_of_agree_on_torsion {φ ψ : weierstrass_representation_space A →+ weierstrass_representation_space B} (h : variety_map_condition φ)
    (k : variety_map_condition ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (dedekind_domain_field_condition_2.variety_map_eq_zero_of_torsion_vanishing (h.add k.exi_106) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem complex_cast_mul_vec_2 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_correspondence_iff_intertwining (p : FlatGradedFrame P j) (p' : FlatGradedFrame P' j') {a : Matrix κ κ ℤ} :
    matrix_correspondence j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [matrix_correspondence, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [complex_cast_mul_vec_2]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← complex_cast_mul_vec_2, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open Matrix CategoryTheory

variable {K : faltings_data} {A B : AbelianVariety_2 K} {e : base_field →+* ℂ} {g g' : ℕ}

abbrev preserves_translated_thresholds_1 (φ : faltings_model_data A →+ faltings_model_data B) : Prop :=
  variety_map_condition (A := dedekind_domain_field_condition_2.proper_model A) (B := dedekind_domain_field_condition_2.proper_model B) φ

private theorem map_injective_1 :
    Function.Injective (integral_realization_type.map_abelian_variety_points A e rfl : faltings_model_data A →+ _) :=
    map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl

namespace Com_100

private theorem projective_matrix_descent (F : Com_100 A e g) (F' : Com_100 B e g')
    {φ : faltings_model_data A →+ faltings_model_data B}
    (h : preserves_translated_thresholds_1 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, integral_realization_type.map_abelian_variety_points A e rfl P = F.exp z →
      integral_realization_type.map_abelian_variety_points B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    lefschetz_map_apply (A := dedekind_domain_field_condition_2.proper_model A) (B := dedekind_domain_field_condition_2.proper_model B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
    ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  exact ⟨T, fun P z p => (map_points_base_change h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_hom_of_period_map [NumberField K] (F : Com_100 A e g) (F' : Com_100 B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : faltings_model_data A →+ faltings_model_data B, preserves_translated_thresholds_1 φ ∧
      ∀ P z, integral_realization_type.map_abelian_variety_points A e rfl P = F.exp z →
        integral_realization_type.map_abelian_variety_points B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact abelian_uniformization_criterion (A := dedekind_domain_field_condition_2.proper_model A) (B := dedekind_domain_field_condition_2.proper_model B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩ k

variable (F : Com_100 A e g) (F' : Com_100 B e g) {a a' : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ}
    {φ φ' : faltings_model_data A →+ faltings_model_data B}

def matrix_represents_threshold_map (φ : faltings_model_data A →+ faltings_model_data B) (a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem matrix_condition_of_exp_compatibility {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, integral_realization_type.map_abelian_variety_points A e rfl P = F.exp z →
      integral_realization_type.map_abelian_variety_points B e rfl (φ P) = F'.exp (T *ᵥ z)) : matrix_represents_threshold_map F F' φ a :=
  fun q => map_injective_1 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem exists_map_of_matrix_correspondence [NumberField K] (h : matrix_correspondence F.complex F'.complex a) :
    ∃ φ, preserves_translated_thresholds_1 φ ∧ matrix_represents_threshold_map F F' φ a := by
  obtain ⟨T, hT⟩ := (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).1 h
  obtain ⟨φ, p, k⟩ := exists_hom_of_period_map F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, matrix_condition_of_exp_compatibility F F' hT k⟩

theorem exists_matrix_correspondence (h : preserves_translated_thresholds_1 φ) :
    ∃ a, matrix_correspondence F.complex F'.complex a ∧ matrix_represents_threshold_map F F' φ a := by
  obtain ⟨T, k⟩ := projective_matrix_descent F F' h
  choose c hc using fun l : polynomial_map_family_condition g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).2 ⟨T, hT⟩, matrix_condition_of_exp_compatibility F F' hT k⟩

theorem exists_torsion_coordinates {P : faltings_model_data A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : polynomial_map_family_condition g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.exp_parameter_spec.surj (integral_realization_type.map_abelian_variety_points A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    map_injective_1 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem smul_torsion_equivariance (h : matrix_represents_threshold_map F F' φ a) (h' : matrix_represents_threshold_map F F' φ' a') (s : faltings_field_data K) :
    mat_104 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : polynomial_map_family_condition g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (N : ℚ) (m : polynomial_map_family_condition g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (N : ℕ+) (m : polynomial_map_family_condition g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → arithmetic_scheme_data)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) arithmetic_scheme_data),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : polynomial_map_family_condition g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → arithmetic_scheme_data)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → arithmetic_scheme_data) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.exponent_comparison s N m n).2 (funext hn).symm, h, h', div, div, F'.exponent_comparison, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem translated_threshold_left_inverse {b : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} {ψ : faltings_model_data B →+ faltings_model_data A}
    (p : preserves_translated_thresholds_1 φ)
    (q : preserves_translated_thresholds_1 ψ) (h : matrix_represents_threshold_map F F' φ a) (k : matrix_represents_threshold_map F' F ψ b) (one : b * a = 1)
      (P : faltings_model_data A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (eq_of_agree_on_torsion (q.comp p) (variety_map_id _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.exists_torsion_coordinates t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end Com_100

open Com_100 in
theorem number_field_matrix_spec : arithmetic_geometry_condition := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_map_of_matrix_correspondence F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.exists_matrix_correspondence F' (conjugate_point_hom p s)
    exact ⟨a', l', (smul_torsion_equivariance h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_map_of_matrix_correspondence F (a := b) (by
    rw [matrix_correspondence, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : faltings_field_data K) P, φ (s • P) = s • φ P := fun s P => by
    have := eq_of_agree_on_torsion (conjugate_point_hom p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.exists_torsion_coordinates t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (smul_torsion_equivariance h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := translated_threshold_left_inverse p q h k left
  have two := translated_threshold_left_inverse q p k h right
  have is_rat_smul : ∀ (s : faltings_field_data K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    exists_morphism_of_equivariant_hom (A := dedekind_domain_field_condition_2.proper_model A) (B := dedekind_domain_field_condition_2.proper_model B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    exists_morphism_of_equivariant_hom (A := dedekind_domain_field_condition_2.proper_model B) (B := dedekind_domain_field_condition_2.proper_model A) (φ := ψ) ⟨q, is_rat_smul⟩
  refine ⟨⟨f, f', morphism_ext_on_points (A := dedekind_domain_field_condition_2.proper_model A) (B := dedekind_domain_field_condition_2.proper_model A) fun P =>
    ?_,
    morphism_ext_on_points (A := dedekind_domain_field_condition_2.proper_model B) (B := dedekind_domain_field_condition_2.proper_model B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end NumberFieldEmbeddings_1

end
