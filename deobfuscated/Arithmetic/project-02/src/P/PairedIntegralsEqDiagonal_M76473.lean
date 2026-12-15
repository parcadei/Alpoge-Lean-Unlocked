import P.UniformMordellBound_M06154

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def exists_joint_modular_model (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def differential_tensor_span (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def local_differential_bound_1 (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • exists_joint_modular_model k m (u⁻¹ • D k K u)

end

def has_value_at {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def tensor_differentials (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, differential_tensor_span F m (localRing_1 y)

def paired_integrals_eq_diagonal (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ has_value_at q.1 t T ∧ has_value_at q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def witt_point_condition (x : C.FieldValuedPoint) (t : C.field) : Prop := ∀ f, regular_at_point x.exists_balanced_affine_rescaling f ↔ ∃ a ∈ localRing_1 x.exists_balanced_affine_rescaling, f = t * a

def Wei_100 (x : C.FieldValuedPoint) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • exists_joint_modular_model F m (D F _ t) ∈ C.tensor_differentials T m ∧ regular_at_point x.exists_balanced_affine_rescaling (s - algebraMap F _ a) ∧ a ≠ 0

def point_height_condition [NumberField F] (x : C.FieldValuedPoint) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  witt_point_condition x t → (∀ v, Wei_100 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.paired_integrals_eq_diagonal σ m (s v) t ≤ 1) →
  (∀ v, Wei_100 x T m t (s' v) (a' v) ∧ local_differential_bound_1 (s' v • exists_joint_modular_model F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def is_curve_cover {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve_1 E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def sharp_mordell_bound_with_three_real_params (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : SmoothCurve_1 E) (p : C'.X ⟶ P.C.X) (x' : C'.FieldValuedPoint) S,
  finrank ℚ F ≤ r → P.C.prime_matrix_condition_of_siegel_geometry = g → P.Δ.card = n → P.residue_degree_eq_finrank_of_surjective = n → is_curve_cover p → p x'.exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling →
  P.uniform_mordell_bound_1 S → ∀ m : ℕ, 0 < m → point_height_condition x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def sharp_mordell_conjecture_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (m : ℕ),
  (∀ x : C.FieldValuedPoint, ∃ t, witt_point_condition x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • exists_joint_modular_model F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • exists_joint_modular_model F m (D F _ t) = s' • exists_joint_modular_model F m (D F _ t') → C.paired_integrals_eq_diagonal σ m s t = C.paired_integrals_eq_diagonal σ m s' t'

def curve_base_change_condition : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurve_1 F), (∃ (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X), is_curve_cover p) ∧ ∀ (C' : SmoothCurve_1 E)
    (p : C'.X ⟶ C.X), is_curve_cover p → C'.prime_matrix_condition_of_siegel_geometry = C.prime_matrix_condition_of_siegel_geometry ∧ ∃ e : C.FieldValuedPoint → C'.FieldValuedPoint,
      (∀ x, p ⁻¹' {x.exists_balanced_affine_rescaling} = {(e x).exists_balanced_affine_rescaling}) ∧ ∀ x j, is_local_expansion x j → ∃ j', is_local_expansion (e x) j' ∧
        regular_away_from_pole_algebra j' = exists_countable_compatible_extension (regular_away_from_pole_algebra j) E ∧ ∀ y χ χ', BoundedPowerSeriesSum j y χ → (BoundedPowerSeriesSum j' (e y) χ' ↔
          ∀ (c : regular_away_from_pole_algebra j) (c' : regular_away_from_pole_algebra j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def sharp_mordell_conjecture_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) j (n m : ℕ)
  (y : Fin n → C.FieldValuedPoint) (χ : Fin n → regular_away_from_pole_algebra j →ₐ[F] F) (h : ℝ), is_local_expansion x j → 0 < m →
  (∀ i, BoundedPowerSeriesSum j (y i) (χ i)) → (point_height_condition x (.range fun i => (y i).exists_balanced_affine_rescaling) m h ↔ character_family_height_bound m χ h)

def sharp_mordell_conjecture_5 : Prop := ∀ (g r : ℕ) (a b B : ℝ), (sharp_mordell_bound_with_three_real_params g 0 r a b B ↔ uniform_bound_with_two_nat_three_real_params g r a b B) ∧
  ∀ n, sharp_mordell_bound_with_three_real_params g n r (1 + a) (1 + a) B ↔ uniform_error_estimate g n r a B

end w_arith.SmoothCurve_1
