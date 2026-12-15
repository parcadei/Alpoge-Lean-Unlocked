module
public import P.StableLiftFamilySucc_M78429
public import P.DegreeHeightCondition_M54094

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Lang_1
open AbcStatement_1 NumberField Height MvPolynomial Module

def uniform_exponent_degree_bounds (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m 0 f),
    height_index_condition g P T → invariant_family_height_bound g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Quo_100 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.projective_height_1 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def arithmetic_degree_bounds (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m 0 f),
    height_index_condition g P T → invariant_family_height_bound g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Quo_100 g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      Specialises_1 P.x y → Exceptional_1 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.projective_height_1 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def specialized_root_height_bound : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), height_polynomial_bound g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def prime_power_specialization_condition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  height_index_condition g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, Quo_100 g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, Bounded_1 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def number_field_extension_condition_47 : Prop := ∀ G G', Lift G G' → quot_of_size_height_bound G → specialized_root_height_bound G'
def number_field_extension_condition_10 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Field.log_height_bound_of_nonvanishing G → specialized_root_height_bound G →
  prime_power_specialization_condition G'
def number_field_extension_condition_29 : Prop := ∀ G G', Lift G G' → prime_power_specialization_condition G → bombieri_lang_height_bound_4 G (faltings_coset_bound G) → uniform_exponent_degree_bounds G' (faltings_coset_bound G')
def number_field_polynomial_vanishing_condition : Prop := ∀ G G', Lift G G' → prime_power_specialization_condition G → EffectiveHeightBounds.degree_height_condition_1 G G → arithmetic_degree_bounds G' G'
def prime_power_lift_condition : Prop := ∀ e C, uniform_exponent_degree_bounds e C → witt_lift_valuation_condition

theorem stable_lift_of_prime_power_window_1 (size : effective_bound_condition_9) (height : effective_coset_bound_of_lift) (point : Field.bounded_polynomial_representation_3) (root : number_field_extension_condition_47)
    (sections : number_field_extension_condition_10) {G : ℕ → ℕ} (h : Num_100 G) : StableLiftFamily (jump_1 (jump_1^[3] G)) prime_power_specialization_condition := by
  have la : StableLiftFamily (jump_1^[3] G) Pol_100.EquivariantRadialContraction := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.prime_power_window_iterate_jump_1 3
  generalize jump_1^[3] G = H at la h₃
  replace la : StableLiftFamily H^[99 ^ 0] Pol_100.EquivariantRadialContraction := la
  have he := h₃.stable_lift_family_succ 0 fun _ h' => height _ _ h'
  have chart_linear_comp_eq_transition := h₃.stable_lift_family_succ 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have transformed_chart_value := h₃.stable_lift_family_succ 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.stable_lift_family_succ 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (chart_linear_comp_eq_transition.at h₃ 2) (transformed_chart_value.at h₃ 2)).next h₃

end w_arith.V.EffectiveForm_1.Lang_1
