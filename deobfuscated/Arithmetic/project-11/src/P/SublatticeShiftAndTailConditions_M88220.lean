import P.MapOfEquivAddSmul_M83433
import P.Jump_M41329
import P.TowerConstants_M30169

section

noncomputable section
namespace w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open NumberField MvPolynomial TrivSqZeroExt w_arith.V.EffectiveForm_1
open Fintype (card)

def exists_sum_mul_of_mem_gen {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def coordinate_factor {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def exists_dual_coordinate_expansion {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure SublatticeShiftAndTailConditions {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def bounded_sum_absolute_values : Prop := ∀ B : ℕ, 0 < B → SublatticeShiftAndTailConditions (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → SublatticeShiftAndTailConditions w B (w B.factorial)

def aeval_eq_prod_specializations : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), Bounded_1 g H →
  ∃ R : MvPolynomial τ ℤ, Bounded_1 ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = exists_sum_mul_of_mem_gen z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def dual_number_evaluation_identities : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (exists_dual_coordinate_expansion y v) f = inl (aeval y f) + inr (map_of_equiv_add_smul y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), exists_sum_mul_of_mem_gen (exists_dual_coordinate_expansion z β) = exists_dual_coordinate_expansion (exists_sum_mul_of_mem_gen z) (coordinate_factor z β)

def weighted_height_inequality_with_error : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), SublatticeShiftAndTailConditions w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (exists_dual_coordinate_expansion (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (exists_dual_coordinate_expansion (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def is_measure_continuous : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), SublatticeShiftAndTailConditions w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def absolute_value_equivalence_2 : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), SublatticeShiftAndTailConditions w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def strict_coordinate_bound_1 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (coordinate_factor z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def separable_root_coordinate_interpolation : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (coordinate_factor z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def minpoly_splits_with_distinct_roots : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def number_field_height_condition_26 : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  Bounded_1 g H → ∃ R : MvPolynomial τ ℤ, Bounded_1 (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = exists_sum_mul_of_mem_gen z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def coeff_prod_linear_forms_formula : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, Bounded_1 g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, Bounded_1 (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (exists_sum_mul_of_mem_gen z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def scaled_polynomial_transform_abs_bound : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → Bounded_1 g x → SublatticeShiftAndTailConditions w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, Bounded_1 (G g) f → w (map_of_equiv_add_smul (exists_sum_mul_of_mem_gen z) (coordinate_factor z β) f) ≤ Λ * w (aeval (exists_sum_mul_of_mem_gen z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * map_of_equiv_add_smul z β x) ≤ Λ

def local_absolute_value_bound_4 : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  ExplicitBounds_1.NumberFieldIdeals_1.complex_element_condition m (τ (z a)) → (exists_sum_mul_of_mem_gen z = fun i => (e i : F)) →
  ((coordinate_factor z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, Bounded_1 (G g) f → weighted_integer_polynomial_condition (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def abs_value_condition_of_bombieri_lang : Prop := bombieri_lang_height_conjecture_1 → aeval_eq_prod_specializations
def absolute_value_lift_3 : Prop := bombieri_lang_height_conjecture_1 → aeval_eq_prod_specializations → ∀ G G', theta_locus_at 1 G G' → number_field_height_condition_26 G'
def absolute_value_bound_lift : Prop := bombieri_lang_height_conjecture_1 → ∀ G G', Lift G G' → number_field_height_condition_26 G → coeff_prod_linear_forms_formula G'
def absolute_value_bound_transfer_along_lift : Prop := bombieri_lang_height_conjecture_1 → dual_number_evaluation_identities → weighted_height_inequality_with_error → is_measure_continuous → absolute_value_equivalence_2 → ∀ G G', Lift G G' →
  coeff_prod_linear_forms_formula G → scaled_polynomial_transform_abs_bound G'
def archimedean_place_bound : Prop := bombieri_lang_height_conjecture_1 → ExplicitBounds_1.LocalArithmetic_1.Moc_101.tower_local_absolute_value_condition → ExplicitBounds_1.NumberFieldIdeals_1.finite_place_eval_integrality_criterion → bounded_sum_absolute_values → strict_coordinate_bound_1 →
  ∀ G G', Lift G G' → scaled_polynomial_transform_abs_bound G → local_absolute_value_bound_4 G'
def absolute_height_bound : Prop := bombieri_lang_height_conjecture_1 → bounded_sum_absolute_values → separable_root_coordinate_interpolation → minpoly_splits_with_distinct_roots → ∀ G G', Lift G G' →
  scaled_polynomial_transform_abs_bound G → local_absolute_value_bound_4 G → polynomial_weight_condition_10 G'

structure ModelLiftingPrinciples : Prop where
  inertia_action_of_finite_order : bounded_sum_absolute_values
  roots : abs_value_condition_of_bombieri_lang
  dual : dual_number_evaluation_identities
  product : weighted_height_inequality_with_error
  separation : is_measure_continuous
  vector : absolute_value_equivalence_2
  strict : strict_coordinate_bound_1
  coordinate_factor : separable_root_coordinate_interpolation
  split : minpoly_splits_with_distinct_roots
  maps : absolute_value_lift_3
  analytic_immersion_algebraic_dependence : absolute_value_bound_lift
  speed : absolute_value_bound_transfer_along_lift
  integral : archimedean_place_bound
  eq_of_coefficient_map_eq : absolute_height_bound

end w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
