import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ArithmeticAction_M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z

open EllipticFunctionArithmetic (complex_polynomial_relation IsCM_1 complex_zero_locus_of_ideal Alg_100)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev DirectionalValuationData (β : Type) : Type := hyp.Germ β

def map_directional_valuation_data {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : DirectionalValuationData A →+* DirectionalValuationData B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def complex_constant_hom : ℂ →+* DirectionalValuationData ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def coordinate_sequences {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → DirectionalValuationData ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : DirectionalValuationData ℂ)

def directional_dimension (K0 : IntermediateField ℚ ℂ) (s : Set (DirectionalValuationData ℂ)) : ℕ∞ :=
  letI : Algebra K0 (DirectionalValuationData ℂ) := (complex_constant_hom.comp (algebraMap K0 ℂ)).toAlgebra
  AnalyticFieldExtensions_1.exi_111 K0 s

def eventual_vanishing_ideal_set {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def map_directional_valuation_data_injective : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (map_directional_valuation_data f)

def analytic_extension_condition_48 : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (DirectionalValuationData C)

def germ_derivation_constants_descend : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : DirectionalValuationData F, Filter.Germ.map D f = 0 → ∃ c : DirectionalValuationData C, map_directional_valuation_data (algebraMap C F) c = f

def analytic_field_condition_14 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (DirectionalValuationData C) (DirectionalValuationData F) := (map_directional_valuation_data (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (DirectionalValuationData C) (DirectionalValuationData F) (DirectionalValuationData F), ∀ f : DirectionalValuationData F, D' f = Filter.Germ.map D f

def analytic_extension_condition_2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : DirectionalValuationData C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (map_directional_valuation_data (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : DirectionalValuationData F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : DirectionalValuationData C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def analytic_field_condition_9 : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev analytic_parameter_space : Type := Set.Ioo (0 : ℝ) 1

def analytic_function_family : Set (analytic_parameter_space → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : analytic_parameter_space, f t = F t}

def analytic_on_complex_ball : Subalgebra ℂ (analytic_parameter_space → ℂ) where
  carrier := analytic_function_family
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def analytic_extension (f : analytic_parameter_space → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def det_eq_vandermonde_sum (f : analytic_parameter_space → ℂ) : analytic_parameter_space → ℂ := fun t => deriv (analytic_extension f) t

def analytic_on_ball_is_domain : Prop := IsDomain analytic_on_complex_ball

def rank_one_analytic_subfield_condition : Prop := ∀ f ∈ analytic_on_complex_ball, f ≠ 0 → {t : analytic_parameter_space | f t = 0}.Countable

def intermediate_field_condition_88 : Prop :=
  ∀ [IsDomain analytic_on_complex_ball], ∃ D : Derivation ℂ (FractionRing analytic_on_complex_ball) (FractionRing analytic_on_complex_ball),
    (∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = det_eq_vandermonde_sum f ∧
      D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f) = algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) g) ∧
    ∀ u : FractionRing analytic_on_complex_ball, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing analytic_on_complex_ball) c = u

def transcendental_of_nonconstant_on_ball : Prop := ∀ f : analytic_on_complex_ball, (∃ s t : analytic_parameter_space, (f : analytic_parameter_space → ℂ) s ≠ (f : analytic_parameter_space → ℂ) t) → Transcendental ℂ f

def residue_comparison_index_condition : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def coordinate_valuation_1 : Prop :=
  ∀ z : analytic_parameter_space → ℂ, z ∈ analytic_on_complex_ball → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ analytic_on_complex_ball ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ analytic_on_complex_ball ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ analytic_on_complex_ball ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ analytic_on_complex_ball ∧
      (∀ s : analytic_parameter_space,
        let t : analytic_parameter_space → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : analytic_parameter_space → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : analytic_parameter_space → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : analytic_parameter_space → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        det_eq_vandermonde_sum P s = det_eq_vandermonde_sum t s * (P s ^ 2 - Q s) ∧ det_eq_vandermonde_sum Q s = det_eq_vandermonde_sum t s * (4 * (P s * Q s - R s)) ∧
          det_eq_vandermonde_sum R s = det_eq_vandermonde_sum t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            AnalyticFieldExtensions_1.coordinate_combination Q R s = AnalyticFieldExtensions_1.complex_differential_factor (z s)) ∧
      ((∃ s s' : analytic_parameter_space, z s ≠ z s') → ∃ s s' : analytic_parameter_space, AnalyticFieldExtensions_1.complex_differential_factor (z s) ≠ AnalyticFieldExtensions_1.complex_differential_factor (z s'))

def adjoint_mem_and_neg_eigenvalue : Prop :=
  ∀ z w : analytic_parameter_space → ℂ, z ∈ analytic_on_complex_ball → w ∈ analytic_on_complex_ball → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : analytic_parameter_space, z s ≠ z s') → (∃ s s' : analytic_parameter_space, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![AnalyticFieldExtensions_1.complex_differential_factor (z s), AnalyticFieldExtensions_1.complex_differential_factor (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z s)) (AnalyticFieldExtensions_1.complex_differential_factor (w s))

def adjoint_translation_formula : Prop :=
  ∀ (com_109 : Type) [Field com_109] [Algebra com_109 ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent com_109 (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin com_109 (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → analytic_parameter_space → ℂ, (∀ i, z i ∈ analytic_on_complex_ball) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) com_109,
            (∀ s, MvPolynomial.aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : analytic_parameter_space, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def analytic_subfield_condition_6 : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def analytic_subfield_condition_1 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def matrix_pair_weight : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def analytic_field_relation_condition : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), complex_polynomial_relation N (σ x) (σ y) ↔ complex_polynomial_relation N x y) ∧
    ∀ x : ℂ, IsCM_1 (σ x) ↔ IsCM_1 x

def complex_tuple_rank_condition {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := AnalyticFieldExtensions_1.complex_dimension_condition {x} r

def coordinate_sequence_condition_1 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, complex_tuple_rank_condition (x m) r ∧ (w : ℕ∞) ≤ AnalyticFieldExtensions_1.exi_111 K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ complex_polynomial_relation N (x m i) (x m k)

def eventual_vanishing_ideal_invariance : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (coordinate_sequence_condition_1 K0 x r w → coordinate_sequence_condition_1 K0 (fun m i => σ m (x m i)) r w) ∧
      eventual_vanishing_ideal_set K0 (fun m i => σ m (x m i)) = eventual_vanishing_ideal_set K0 x

def multivariate_polynomial_condition_29 : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def analytic_field_extension_principle : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ complex_zero_locus_of_ideal q, (AnalyticFieldExtensions_1.polynomial_ideal_complexity q : ℕ∞) ≤ AnalyticFieldExtensions_1.exi_111 K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) Alg_100, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap Alg_100 ℂ) F ∈ q

def analytic_descent_1 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ complex_zero_locus_of_ideal q,
    (∀ F : MvPolynomial (Fin n) Alg_100, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap Alg_100 ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), complex_polynomial_relation N (x i) (x k) → ∀ y ∈ complex_zero_locus_of_ideal q, complex_polynomial_relation N (y i) (y k)) ∧
        ∀ r : ℕ, AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal q) r ↔ complex_tuple_rank_condition x r

def prime_local_pairing_lower_bounds : Prop :=
  ∀ (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → IsAlgebraic (IntermediateField.adjoin Alg_100 {x}) y

def matrix_orbit_condition {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z t) ∈ AnalyticFieldExtensions_1.complex_polynomial_locus IndependentResidueFamily ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ FilteredCoefficientConditions → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def analytic_extension_condition_80 : Prop :=
  ∀ (n : ℕ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (FilteredCoefficientConditions : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ FilteredCoefficientConditions → i ∈ FilteredCoefficientConditions) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (Adj_101 : Finset (Fin n → ℂ)),
      (∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ AnalyticFieldExtensions_1.mobius_family_condition IndependentResidueFamily a FilteredCoefficientConditions g z) →
      c * T ^ ε < (Adj_101.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          matrix_orbit_condition IndependentResidueFamily a FilteredCoefficientConditions g z ∧ z 0 ∈ Adj_101

def analytic_field_hypothesis_1 : Prop := AnalyticFieldExtensions_1.analytic_function_condition_1 → analytic_extension_condition_80

def PolynomialValueReconstruction (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), coordinate_sequence_condition_1 K0 x r w →
    (n : ℕ∞) + w ≤ r + directional_dimension K0 (Set.range (coordinate_sequences x))

def analytic_field_condition_at (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), coordinate_sequence_condition_1 K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + directional_dimension K0 (Set.range (coordinate_sequences x))

def bounded_hypersurface_condition_2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → analytic_extension_condition_80 → ∀ n : ℕ, PolynomialValueReconstruction n

def ValuativeRankOneBounds {n : ℕ} (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ FilteredCoefficientConditions ↔ IsCM_1 (y i)) ∧ (∀ i ∈ FilteredCoefficientConditions, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ FilteredCoefficientConditions → a i ∈ T ∧ a i ∉ FilteredCoefficientConditions ∧ ∃ N : ℕ, complex_polynomial_relation N (y (a i)) (y i)

open Classical in
def complexify_polynomials {n : ℕ} {K0 : IntermediateField ℚ ℂ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  IndependentResidueFamily.image (MvPolynomial.map (algebraMap K0 ℂ))

def coordinate_field : Prop := ∀ n : ℕ, analytic_field_condition_at n → PolynomialValueReconstruction n

def projective_image_homogenization_principle : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → analytic_extension_condition_80 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      coordinate_sequence_condition_1 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n)
          (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ coordinate_sequence_condition_1 K0 x' r 0 ∧
          directional_dimension K0 (Set.range (coordinate_sequences x')) = directional_dimension K0 (Set.range (coordinate_sequences x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ eventual_vanishing_ideal_set K0 x' ↔ F ∈ Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, ValuativeRankOneBounds T FilteredCoefficientConditions a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = x' m

def analytic_field_bound_1 (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM_1 x → complex_polynomial_relation N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → IsCM_1 x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ complex_polynomial_relation N x x

def analytic_field_condition_1 : Prop :=
  ∀ c κ : ℝ, analytic_field_bound_1 c κ → analytic_extension_condition_80 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      coordinate_sequence_condition_1 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n)
          (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ coordinate_sequence_condition_1 K0 x' r 0 ∧
          directional_dimension K0 (Set.range (coordinate_sequences x')) = directional_dimension K0 (Set.range (coordinate_sequences x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ eventual_vanishing_ideal_set K0 x' ↔ F ∈ Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, ValuativeRankOneBounds T FilteredCoefficientConditions a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = x' m

def analytic_field_condition_7 : Prop := EllipticFunctionArithmetic.galois_integral_coordinate → analytic_field_condition_1 → projective_image_homogenization_principle

theorem analytic_intermediate_field_condition_5 : analytic_field_condition_7 := by
  intro h_loc_20689 h_loc_9893 A B hA hU h_loc_19122
  obtain ⟨κ, hκ, h_mem_884⟩ := h_loc_20689 B
  obtain ⟨c, hc, h_loc_20633⟩ := h_mem_884 A hA hU
  exact h_loc_9893 c κ ⟨hκ, hc, h_loc_20633⟩ h_loc_19122

def adjoin_selected_coordinates {n : ℕ} (K0 : IntermediateField ℚ ℂ) (summand_witt_lift : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ summand_witt_lift '' (J : Set (Fin n)))

open Classical in
def polynomial_path_condition {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n)
    (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (summand_witt_lift : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z t i)) (AnalyticFieldExtensions_1.complex_differential_factor (z t k))) ∧ complex_polynomial_relation N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z t i)) (AnalyticFieldExtensions_1.complex_differential_factor (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ FilteredCoefficientConditions).image a).card ≤ I.card + T.card ∧
    x0 ∈ AnalyticFieldExtensions_1.complex_polynomial_locus IndependentResidueFamily ∧ (∀ i ∈ J, x0 i = summand_witt_lift i) ∧
    AlgebraicIndependent (adjoin_selected_coordinates K0 summand_witt_lift J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (adjoin_selected_coordinates K0 summand_witt_lift J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (adjoin_selected_coordinates K0 summand_witt_lift J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval summand_witt_lift F = 0

def prime_level_subgroup_1 : Prop :=
  AnalyticFieldExtensions_1.analytic_polynomial_condition_local → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (summand_witt_lift : Fin n → ℂ),
      ValuativeRankOneBounds T FilteredCoefficientConditions a summand_witt_lift → matrix_orbit_condition IndependentResidueFamily a FilteredCoefficientConditions g z → AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = summand_witt_lift → polynomial_path_condition K0 T FilteredCoefficientConditions a IndependentResidueFamily z summand_witt_lift

def intermediate_field_analyticity_2 : Prop :=
  AnalyticFieldExtensions_1.analytic_polynomial_condition_local → ∀ n : ℕ, (∀ n' < n, PolynomialValueReconstruction n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), coordinate_sequence_condition_1 K0 x r 0 →
      ∀ (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ eventual_vanishing_ideal_set K0 x ↔ F ∈ Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, ValuativeRankOneBounds T FilteredCoefficientConditions a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            matrix_orbit_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z ∧ AnalyticFieldExtensions_1.complex_coordinate_transform_1 (z 0) = x m ∧ polynomial_path_condition K0 T FilteredCoefficientConditions a (complexify_polynomials IndependentResidueFamily) z (x m)) →
          (n : ℕ∞) ≤ r + directional_dimension K0 (Set.range (coordinate_sequences x))

def analytic_extension_condition_75 : Prop := AnalyticFieldExtensions_1.analytic_polynomial_condition_local → coordinate_field → projective_image_homogenization_principle → prime_level_subgroup_1 → intermediate_field_analyticity_2 → bounded_hypersurface_condition_2

def coordinate_set_condition_1 {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, IsCM_1 c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, complex_polynomial_relation N (x a) (x i)

def coordinate_independence_mod_ideal {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  coordinate_set_condition_1 (complex_zero_locus_of_ideal p) T' ∧ T'.card = sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal p) r}

def exists_bounded_algebraic_correspondence_1 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), coordinate_independence_mod_ideal p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ complex_zero_locus_of_ideal p, EllipticFunctionArithmetic.Bou_100 N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → AnalyticFieldExtensions_1.local_derivation_defect q < AnalyticFieldExtensions_1.local_derivation_defect p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ complex_zero_locus_of_ideal q, EllipticFunctionArithmetic.Bou_100 N y i k

def finite_witnesses_for_derivation_defect_drop : Prop := (∀ n : ℕ, PolynomialValueReconstruction n) → exists_bounded_algebraic_correspondence_1

def field_extension_path_criterion : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ AnalyticFieldExtensions_1.local_derivation_defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → AnalyticFieldExtensions_1.local_derivation_defect q < e →
          ∃ q' ∈ Qs, q' ≤ q

def finite_derivation_defect_drop_condition : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        AnalyticFieldExtensions_1.local_derivation_defect q < AnalyticFieldExtensions_1.local_derivation_defect q'}.Finite

def analytic_subfield_condition : Prop := exists_bounded_algebraic_correspondence_1 → field_extension_path_criterion

def matrix_index_list_1 : Prop := field_extension_path_criterion → finite_derivation_defect_drop_condition

def analytic_field_uniformity : Prop := AnalyticFieldExtensions_1.coordinate_field_polynomial_system_condition → AnalyticFieldExtensions_1.analytic_polynomial_data_condition_1

def analytic_independence_condition_3 : Prop :=
  AnalyticFieldExtensions_1.analytic_function_condition_1 → AnalyticFieldExtensions_1.analytic_polynomial_condition_local → analytic_field_hypothesis_1 → coordinate_field → projective_image_homogenization_principle → prime_level_subgroup_1 → intermediate_field_analyticity_2 → finite_witnesses_for_derivation_defect_drop → analytic_subfield_condition → AnalyticFieldExtensions_1.coordinate_field_polynomial_system_condition

def analytic_specialization_condition_1 : Prop :=
  AnalyticFieldExtensions_1.analytic_function_condition_1 → AnalyticFieldExtensions_1.analytic_polynomial_condition_local → analytic_field_hypothesis_1 → coordinate_field → projective_image_homogenization_principle → prime_level_subgroup_1 → intermediate_field_analyticity_2 → finite_witnesses_for_derivation_defect_drop → analytic_subfield_condition → matrix_index_list_1 → AnalyticFieldExtensions_1.coordinate_field_polynomial_solution_condition

def analytic_relation_condition_8 : Prop :=
  AnalyticFieldExtensions_1.analytic_function_condition_1 → AnalyticFieldExtensions_1.analytic_polynomial_condition_local → analytic_field_hypothesis_1 → coordinate_field → projective_image_homogenization_principle → prime_level_subgroup_1 → intermediate_field_analyticity_2 → finite_witnesses_for_derivation_defect_drop → analytic_subfield_condition → analytic_field_uniformity → AnalyticFieldExtensions_1.analytic_polynomial_data_condition_1

theorem polynomial_bound_of_weierstrass_height : AnalyticFieldExtensions_1.coordinate_field_polynomial_system_condition ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → field_extension_path_criterion := Iff.rfl

theorem polynomial_criterion_of_weierstrass_height : AnalyticFieldExtensions_1.coordinate_field_polynomial_solution_condition ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → finite_derivation_defect_drop_condition := Iff.rfl

theorem field_condition_8 : map_directional_valuation_data_injective := fun _ _ _ _ f => (map_directional_valuation_data f).injective

theorem rank_one_bounds_of_cm {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, IsCM_1 (y i)) :
    ValuativeRankOneBounds ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end AnalyticFieldExtensions_1.Z
