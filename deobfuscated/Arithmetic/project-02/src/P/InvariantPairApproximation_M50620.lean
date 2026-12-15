import P.ThetaValueTable_M68268
import P.PrimitiveRootIffExistsEmbedding_M73971
import P.PrescribedLocalFactors_M64153

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField MvPolynomial

def relation_witness_matrix_condition (ζ : base_field) {g N M s : ℕ} (w : paired_residue_indices (Fin g) s → paired_residue_indices (Fin g) N → base_field) :
    Prop := ∃ (e : base_field →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = complex_phase (1 / M ^ 2) ∧ is_period_matrix Ω ∧ κ ≠ 0 ∧ ∀ l b,
    exi_109 N Ω (torsion_card_le_degree_pow M (integer_series_to_laurent l)) b = κ * e (w l b)

namespace The_100

variable {g k m m' : ℕ} (c : The_100 g k m) (c' : The_100 g k m')

structure InvariantPairApproximation (ζ : base_field) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, integer_series_to_laurent a = q • t) → a ∈ c.classes
  table : relation_witness_matrix_condition ζ (M := extension_degree_bound g k) c.table

def graded_pair_condition (q d : ℕ) (S : Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) : Prop :=
  (∀ l, (∃ t, integer_series_to_laurent l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → base_field,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def PrescribedLocalFactors (s : RingAut base_field) (l l' : coordinate_index_type_1 g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure DoublingStablePairs (K : faltings_data) (q d : ℕ) (S : Set (coordinate_index_type_1 g k × coordinate_index_type_1 g k)) :
    Prop where
  zero : ∃ p ∈ S, integer_series_to_laurent p.1 = 0 ∧ integer_series_to_laurent p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, integer_series_to_laurent p'.1 = 2 • (integer_series_to_laurent p.1 + (8 * k * extension_degree_bound g k) • t)) ∧
    ∃ t, integer_series_to_laurent p'.2 = 2 • (integer_series_to_laurent p.2 + (8 * k * extension_degree_bound g k) • t)
  der_100 : ∀ s : faltings_field_data K, ∀ p ∈ S, ∃ p' ∈ S, c.PrescribedLocalFactors s.1 p.1 p'.1 ∧
    c'.PrescribedLocalFactors s.1 p.2 p'.2
  forward : c.graded_pair_condition c' q d S
  backward : c'.graded_pair_condition c q d (Prod.swap ⁻¹' S)

def ValuationExtensionAxioms (K : faltings_data) (q d : ℕ) : Prop := ∃ S, c.DoublingStablePairs c' K q d S

end The_100

def isomorphic_of_invariant_pair_approximation : Prop :=
  ∀ (K : faltings_data) [NumberField K] n n' g k m m' q d ζ (c : The_100 g k m)
  (c' : The_100 g k m') (A B : AbelianVariety_2 K), c.theta_value_entry_nonvanishing K n → c'.theta_value_entry_nonvanishing K n' →
    c.InvariantPairApproximation ζ q (number_field_degree_bound_2 g q d) →
    c'.InvariantPairApproximation ζ q (number_field_degree_bound_2 g q d) → c.Isw_100 A → c'.Isw_100 B → c.ValuationExtensionAxioms c' K q d →
      Isomorphic_1 A B

variable (β : ℕ → ℕ)

def number_field_degree_bound_condition_1 (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, uniformization_principle (β n) n fun {K A e g} F =>
  ∀ (B : AbelianVariety_2 K) (F' : Com_100 B e g) χ E E', equivariant_character_condition χ →
    IsPolarizationOfExponent F.complex E k.factorial →
    IsPolarizationOfExponent F'.complex E' k.factorial → (∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) →
    (∀ s, integral_matrix_pair_condition (F'.law s) (χ s) E' E') → Isomorphic_1 A B →
      ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧
      matrix_correspondence F.complex F'.complex a ∧ (∀ s, mat_104 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def theta_pair_valuation_extension_bound (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : faltings_data) [NumberField K] n r r' g k m m' q R ζ (c : The_100 g k m)
  (c' : The_100 g k m') (A B : AbelianVariety_2 K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    abelian_variety_bound (β n) n A → c.theta_value_entry_nonvanishing K r → c'.theta_value_entry_nonvanishing K r' → c.InvariantPairApproximation ζ q R → c'.InvariantPairApproximation ζ q R →
      c.Isw_100 A → c'.Isw_100 B →
      Isomorphic_1 A B → c.ValuationExtensionAxioms c' K q (D n q)

def uniform_polynomial_height_condition (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : faltings_data) [NumberField K] n (A : AbelianVariety_2 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → abelian_variety_bound (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * extension_degree_bound (faltings_bound A) k ^ 2) →
      ∃ m, ∃ c : The_100 (faltings_bound A) k m, c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H n k) ∧ c.Isw_100 A ∧
        c.InvariantPairApproximation ζ (q n) R

structure EquivariantAnalyticCover (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : SeparatingFormFamily g q C ⊥
  ψ : Fin m → period_coordinate_space (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  invariant_spanning_family_criterion : cover.TranslationInvariantForms ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace EquivariantAnalyticCover

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : EquivariantAnalyticCover g q m C Γ) (Y' : EquivariantAnalyticCover g q m' C' Γ)

def exists_derivation_test_family (a : period_coordinate_space (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def theta_table_compatible (e : base_field →+* ℂ) (c : The_100 g k m) : Prop :=
  ∀ i l, Y.ψ i (torsion_card_le_degree_pow (extension_degree_bound g k) (integer_series_to_laurent l)) = e (c.value i l)

structure ComplexPeriodMap (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    period_vector Y'.cover.Ω (U a) = T *ᵥ period_vector Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def paired_label_condition (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.exists_derivation_test_family 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.exists_derivation_test_family a) (G i) = c * Y'.exists_derivation_test_family a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.exists_derivation_test_family a) Q = 0) → ∀ a, eval (Y.exists_derivation_test_family a) Q = 0

structure AnalyticSolutionChart (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  der_100 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (number_field_degree_bound_2 g q d) (Prod.fst '' S)
  geometric_compatibility : ∃ G, Y.paired_label_condition Y' d S G

def lattice_product_comparison (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end EquivariantAnalyticCover

variable {K : faltings_data} {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g q m : ℕ}
    (F : Com_100 A e g)

def Com_100.TranslationInvariantForms (Y : EquivariantAnalyticCover g q m (integral_realization_type A (e.comp (algebraMap K base_field)))
    (fixing_subgroup (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ period_vector Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).point_morphism = CategoryTheory.CategoryStruct.comp
      (spec_map (σ.1 : ℂ →+* ℂ)) P.point_morphism

structure Com_100.IsForm_1 (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (polynomial_map_family_condition g →
    ℝ) ≃ₗ[ℝ] period_coordinate_space (Fin g))
    (E : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ period_vector Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : polynomial_map_family_condition g → ℤ, ∃ l, T (fun i => x i) = period_lattice_vector l
  form : ∀ x y, real_pairing (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {K : faltings_data} {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g q : ℕ} (F : Com_100 A e g)

private theorem FlatGradedFrame.flat_frame_mul_cancel {P : Matrix (Fin g) (polynomial_map_family_condition g) ℂ} {j B C : Matrix (polynomial_map_family_condition g)
    (polynomial_map_family_condition g) ℝ} (h : FlatGradedFrame P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem complex_cast_matrix_mul_1 (B C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem real_cast_int_matrix_mul (B C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem map_int_real_complex (C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem ramification_form_expansion (C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [real_cast_int_matrix_mul, real_cast_int_matrix_mul, transpose_map]

private theorem period_matrix_mul_vec_injective {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (polynomial_map_family_condition g)
    (polynomial_map_family_condition g) ℤ}
    (hP : N * (period_matrix_1 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.flat_graded_frame.2.1 (by
  have cast (x : polynomial_map_family_condition g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_form_of_period_factorization {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (polynomial_map_family_condition g)
    (polynomial_map_family_condition g) ℤ}
    (hP : N * (period_matrix_1 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsForm_1 Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (polynomial_map_family_condition g → ℝ) ≃ₗ[ℝ] period_coordinate_space (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (period_matrix_mul_vec_injective F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, period_vector]
    congr 3 <;> exact funext fun i => by simp [hT, complexify_vector_1, mulVec, dotProduct]
  · ext <;> simp [hT, period_lattice_vector, mulVec, dotProduct]
  · rw [ramification_form_expansion, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, real_pairing, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem period_lattice_vector_eq_matrix_mul_vec (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    period_vector Ω (period_lattice_vector l) = period_matrix_1 Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, period_vector]
  congr 2

theorem Com_100.exists_polarization_form {Γ} (X : SeparatingFormFamily g q (integral_realization_type A (e.comp (algebraMap K base_field)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ period_vector X.Ω a)) :
    ∃ T E, F.IsForm_1 X.Ω N T E ∧ IsPolarizationOfExponent F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.exi_130.exists_period_linear_equiv
  obtain ⟨j, hj, linear_polynomial_independence_bound⟩ := exists_flat_frame_of_orbit_approximation X.exi_130
  have first (u : polynomial_map_family_condition g) :
    ∃ c : polynomial_map_family_condition g → ℤ, N *ᵥ (period_matrix_1 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ period_vector X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, period_lattice_vector_eq_matrix_mul_vec X.Ω l ▸ e⟩
  have second (u : polynomial_map_family_condition g) : ∃ d : polynomial_map_family_condition g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * period_matrix_1 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : polynomial_map_family_condition g → ℤ) ∘ Sum.inl, (Pi.single u 1 : polynomial_map_family_condition g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, period_lattice_vector_eq_matrix_mul_vec, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * period_matrix_1 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, N * (period_matrix_1 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * period_matrix_1 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ} (h : N * (period_matrix_1 X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (period_matrix_1 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.flat_frame_mul_cancel (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have lie_filtration_condition : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, real_cast_int_matrix_mul, complex_cast_matrix_mul_1, map_int_real_complex, map_int_real_complex,
      ← Matrix.mul_assoc (period_matrix_1 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have bounded_automorphy_condition : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.flat_graded_frame.flat_frame_mul_cancel (by
    dsimp only
    rw [scalar, real_cast_int_matrix_mul, complex_cast_matrix_mul_1, map_int_real_complex, map_int_real_complex, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [complex_cast_matrix_mul_1, complex_cast_matrix_mul_1, map_int_real_complex, ← Matrix.mul_assoc (period_matrix_1 _),
      ← Matrix.mul_assoc, hC,
      F.flat_graded_frame.1, ← Matrix.mul_assoc (period_matrix_1 _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := exists_form_of_period_factorization F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, linear_polynomial_independence_bound.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := linear_polynomial_independence_bound.positive.conjTranspose_mul_mul_same (period_matrix_mul_vec_injective F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← ramification_form_expansion] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, lie_filtration_condition,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, bounded_automorphy_condition,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem Com_100.exists_positive_form_presentation {E : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, is_period_matrix Ω ∧ N.det ≠ 0 ∧ F.IsForm_1 Ω N T E := by
  obtain ⟨Ω, N, C, h_mem_2487, hN, hP, rfl⟩ := exists_nonsingular_period_approximation F.flat_graded_frame alt pos
  obtain ⟨T, hT⟩ := exists_form_of_period_factorization F hP
  exact ⟨Ω, N, T, h_mem_2487, hN, hT⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AnalyticDifferentials_1
namespace NumberFieldEmbeddings_1

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem eve_102 {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem Pro_100.local_linearity_of_projective_doubling (h : Pro_100 f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.exists_siegel_combination_matrix 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have analytic_at_of_det_ne_zero : AnalyticOnNhd ℂ Φ Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hΦ.differentiableOn
  have prepend_two_weights : AnalyticOnNhd ℂ f Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ h.differentiable.differentiableOn
  have relation_witness_weight : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (analytic_at_of_det_ne_zero 0 trivial)
  have mab_100 : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have eval_annihilator_eq_zero_iff : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using relation_witness_weight.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (eval_annihilator_eq_zero_iff.comp two).sub (two.comp eval_annihilator_eq_zero_iff)
  have lin := eve_102 relation_witness_weight.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [mab_100, two.eventually mab_100,
      small.eventually (Pro_100.eventually_zero_of_represents_zero h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have image_mem_target : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (prepend_two_weights _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (image_mem_target z trivial) j).smul (analytic_at_of_det_ne_zero z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (analytic_at_of_det_ne_zero z trivial) j).smul (image_mem_target z trivial)) (by
      filter_upwards [mab_100, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem add_104 {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

theorem exists_computable_theta_bounds :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → base_field) (y : ℕ → base_field)
    (ζ : base_field) (e : base_field →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = complex_phase (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (polynomial_complexity_bound (N * M) g (stage_size_1 M g j) (stage_degree M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), is_period_matrix Ω ∧ κ ≠ 0 ∧
      ∀ (l : paired_residue_indices (Fin g) (N * M)) (b : paired_residue_indices (Fin g) N),
        exi_109 N Ω (torsion_card_le_degree_pow M (integer_series_to_laurent l)) b = κ * e (W (relation_index_1 l)
          (relation_index_1 b))) ↔
      ((operator_compatibility.paired_residue_criterion fun b => y (operator_compatibility.ideal_basis_index_equiv g M b) ≠ 0) ∧
        operator_compatibility.paired_residue_relation ζ (D (g + M)) (T (g + M)) fun b => y (operator_compatibility.ideal_basis_index_equiv g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, integral_weight_bound g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := operator_compatibility.matrix_condition_of_support
  obtain ⟨A, hA, -, dist_mean_fixed_projection⟩ := operator_compatibility.Cone.finite_phase_sum_estimate
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h_loc_9582 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : paired_residue_indices (Fin g) M) :
    theta_value_1 Ω (geometric_differential (matrix_parameter_of_residues c)) = theta_coefficient M Ω c :=
    congrArg _ (by ext <;> simp [residue_period_coordinates, geometric_differential, matrix_parameter_of_residues])
  have rule {κ} (infinite_place_bounds_1 : κ ≠ 0) (L B) :
      integral_weight_bound g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ integral_weight_bound g N M ζ W L B := by
    simp only [integral_weight_bound]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinite_place_bounds_1, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, infinite_place_bounds_1, w⟩ => ?_, fun ⟨⟨exists_integral_regular_representation, exists_polynomial_relations_of_integral⟩, w⟩ => ?_⟩
  · have col (r : paired_residue_indices (Fin g) M) :
      theta_coefficient M Ω r = κ * e (W (polynomial_complexity_bound (N * M) g (stage_size_1 M g (relation_index_1 r))
        (stage_degree M g (relation_index_1 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [period_coordinate_eval_eq h, stable_of_integral_pairing,
        show residue_period_coordinates (0 : paired_residue_indices (Fin g) N) = 0 by
          ext <;> simp [residue_period_coordinates], ← complexity_eq_relation_index (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (relation_index_spec r),
        ← complexity_eq_relation_index (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (theta_value_1 Ω) (residue_vector_eq_inv_smul_period r)).trans
        (.trans (b := theta_value_1 Ω (torsion_card_le_degree_pow M (integer_series_to_laurent (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [real_pairing, polynomial_complexity_bound, complex_phase] using this
    have v (r : paired_residue_indices (Fin g) M) :
      theta_value_1 Ω (geometric_differential (matrix_parameter_of_residues r)) = κ * e (y (operator_compatibility.ideal_basis_index_equiv g M r)) := by
      rw [val, hy _ (operator_compatibility.ideal_basis_index_equiv g M r).2]
      exact col r
    refine ⟨⟨fun b => (operator_compatibility.Cone.theta_value_ne_zero_1 (h_loc_9582.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := dist_mean_fixed_projection g M l (.trans (by decide) (h_loc_9582.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, operator_compatibility.root_of_unity_matrix_sum, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [operator_compatibility.Cone.period_residue_value, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => infinite_place_bounds_1))
    · obtain ⟨l, hl⟩ := (operator_compatibility.ideal_basis_index_equiv g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (operator_compatibility.ideal_basis_index_equiv g N).surjective ⟨B, hB⟩
      obtain rfl : relation_index_1 l = L := congrArg Fin.val hl
      obtain rfl : relation_index_1 b = B := congrArg Fin.val hb
      exact (rule infinite_place_bounds_1 _ _).1 (z ▸ (theta_relation_of_dvd_level hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, infinite_place_bounds_1, h, v⟩ :=
    null g M base_field e ζ z (h_loc_9582.trans hM) M₀ _ exists_integral_regular_representation fun l le x hx => exists_polynomial_relations_of_integral l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, infinite_place_bounds_1, fun l b => (theta_relation_of_dvd_level (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (operator_compatibility.ideal_basis_index_equiv g M r).2)))) l b).1 (z ▸ (rule infinite_place_bounds_1 _ _).2
      (w _ (operator_compatibility.ideal_basis_index_equiv g _ l).2 _ (operator_compatibility.ideal_basis_index_equiv g _ b).2))⟩

theorem relation_witness_matrix_condition.exists_lattice_matrix_basis {ζ : base_field} {g N M : ℕ} {w : paired_residue_indices (Fin g) (N * M) →
    paired_residue_indices (Fin g) N → base_field}
    (h : relation_witness_matrix_condition ζ (M := M) w) (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ N) (hM : N ∣ M) {e : base_field →+* ℂ}
      (he : e ζ = complex_phase (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), is_period_matrix Ω ∧ κ ≠ 0 ∧ ∀ l b,
      exi_109 N Ω (torsion_card_le_degree_pow M (integer_series_to_laurent l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := exists_computable_theta_bounds
  obtain ⟨e', Ω, κ, lie_bracket_eq_zero_of_ne, k⟩ := h
  have inj (s : ℕ) : Function.Injective (relation_index_1 : paired_residue_indices (Fin g) s → ℕ) :=
    Fin.val_injective.comp (operator_compatibility.ideal_basis_index_equiv g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → base_field, ∀ l b, w l b = W (relation_index_1 l) (relation_index_1 b) :=
    ⟨Function.extend relation_index_1 (fun l => Function.extend relation_index_1 (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h_loc_9582 hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ h_loc_9582 hM lie_bracket_eq_zero_of_ne fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end NumberFieldEmbeddings_1

end
