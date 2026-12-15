import P.UniformExponentHeightCondition_M81011
import P.ParametricPolynomialData_M30371
import P.EtaleSolutionCombinedBound_M98778
import P.InvariantSiegelFamily_M34407
import P.CoordinateMinor_M82343
import P.Jump_M41329

noncomputable section

namespace ExplicitBounds_1.ArithmeticPolynomials

open _root_.AbcStatement_1 _root_.NumberField Height MvPolynomial Module

def effective_coset_condition_3 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      w_arith.uniform_parameter_bounds d ι κ n s k (G k) (G k)

def effective_presentation_condition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ w_arith.V.EffectiveForm_1.Bounded_1 g 𝓜.dl ∧
    w_arith.V.EffectiveForm_1.height_polynomial_bound g 𝓜.W ∧ (∀ f, w_arith.V.EffectiveForm_1.height_polynomial_bound g (𝓜.el f)) ∧
      ∀ β, w_arith.V.EffectiveForm_1.Bounded_1 g (𝓜.P β)

def _root_.w_arith.V.EffectiveForm_1.field_coordinate_bound_for_projective_data (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → presentation_ideal_condition_1 𝓜 I →
    presentation_ideal_condition 𝓜 I → effective_presentation_condition g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishes_on_ideal I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → eval_sum_vars c t 𝓜.dl ≠ 0 →
          eval_parameter_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_sum_vars c t 𝓜.dl * v f =
              eval_parameter_polynomial c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              w_arith.V.adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            ExplicitBounds_1.tuple_height_bound_1 e (r * J) t

structure FinitePolynomialPresentation (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] FinitePolynomialPresentation.fintype

def FinitePolynomialPresentation.jacobian_level_condition {σ : Type} (S : FinitePolynomialPresentation σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, w_arith.V.EffectiveForm_1.Bounded_1 g (S.H j)) ∧ ∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (S.R i)

def FinitePolynomialPresentation.satisfies_presentation {σ F : Type} [Fintype σ] [Field F] (S : FinitePolynomialPresentation σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition S.U S.H c ∧
    w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def FinitePolynomialPresentation.presentation_assignment {σ F : Type} (S : FinitePolynomialPresentation σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def number_field_frame_condition (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, w_arith.V.EffectiveForm_1.coordinate_minor x v (a w) ≠ 0) ∧ (∀ w, w_arith.V.EffectiveForm_1.coordinate_minor x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        w_arith.V.adelic_height (w_arith.V.EffectiveForm_1.coordinate_minor x v) (fun I s => x (I s)) a b

def faltings_coset_bound_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FinitePolynomialPresentation σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (ρ i)) → S.jacobian_level_condition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), w_arith.V.EffectiveForm_1.Tangent_1 ρ x v →
        S.satisfies_presentation c (x ∘ .inl) → number_field_frame_condition g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (x ∘ .inl) ∨
          w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (S.presentation_assignment c (x ∘ .inl)) ∨
          ExplicitBounds_1.tuple_height_bound_1 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.w_arith.V.EffectiveForm_1.effective_faltings_coset_bound_candidate (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : FinitePolynomialPresentation σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.jacobian_level_condition g → S.satisfies_presentation c t →
    (w_arith.V.EffectiveForm_1.Exceptional_1 g (S.presentation_assignment c t) → ∃ (S' : FinitePolynomialPresentation σ) (c' : S'.γ → F),
      S'.jacobian_level_condition (G g) ∧ S'.satisfies_presentation c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (ExplicitBounds_1.tuple_height_bound_1 g r fun i : S.T => t i) → ∃ (S' : FinitePolynomialPresentation σ) (c' : S'.γ → F),
      S'.jacobian_level_condition (G g) ∧ S'.satisfies_presentation c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def effective_faltings_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      w_arith.V.EffectiveForm_1.Tangent_1 ρ x v → number_field_frame_condition g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (x ∘ .inl)

def _root_.w_arith.V.EffectiveForm_1.quot_of_size_height_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    w_arith.V.EffectiveForm_1.Quo_100 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def faltings_coset_bound_with (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (ρ i)) → w_arith.V.EffectiveForm_1.Tangent_1 ρ x v →
    (∀ v', w_arith.V.EffectiveForm_1.Tangent_1 ρ x v' → v' = v) ∧ (∀ s l, w_arith.V.EffectiveForm_1.Quo_100 (G g) x (v s l)) ∧
      ∀ I, w_arith.V.EffectiveForm_1.Quo_100 (G g) x (w_arith.V.EffectiveForm_1.coordinate_minor x v I)

def _root_.w_arith.V.EffectiveForm_1.faltings_coset_bound (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.w_arith.V.EffectiveForm_1.coset_bound_condition (G : ℕ → ℕ) : Prop :=
  uniform_exponent_height_condition G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) ∧ NumberFieldPolynomials_2.degree_coefficient_bounds G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) ∧
    field_count_exponent_bound G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) ∧
    uniform_field_count_bound G G ∧ polynomial_count_exponent_bound G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) ∧
      extension_count_exponent_bound G (w_arith.V.EffectiveForm_1.faltings_coset_bound G)

def coset_block_bound (B blockSize_1 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize_1 j) + 1) * (blockSize_1 j + 1)

def coset_block_bound_1 (B blockSize_1 : ℕ → ℕ) : ℕ → ℕ := w_arith.V.EffectiveForm_1.jump_1^[7] (coset_block_bound B blockSize_1)

def effective_faltings_cosets_1 : Prop :=
  ∀ B blockSize_1 : ℕ → ℕ, w_arith.polynomial_bound_condition B → w_arith.block_size_condition blockSize_1 →
    w_arith.V.EffectiveForm_1.Num_100 (coset_block_bound B blockSize_1) ∧ effective_coset_condition_3 (coset_block_bound B blockSize_1)

def uniform_coset_bound : Prop := ∀ G G', w_arith.V.EffectiveForm_1.Lift G G' → w_arith.V.EffectiveForm_1.effective_faltings_coset_bound_candidate G'

def effective_coset_cover : Prop := ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 3 G G' → w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction G'

def coset_count_bound : Prop := ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 3 G G' → effective_coset_condition_3 G →
    w_arith.V.EffectiveForm_1.field_coordinate_bound_for_projective_data G'

def faltings_height_bound : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction →
    w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.field_coordinate_bound_for_projective_data → faltings_coset_bound_2 G'

def effective_theta_locus_bound : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 2 G G' → w_arith.V.EffectiveForm_1.effective_faltings_coset_bound_candidate G → faltings_coset_bound_2 G → effective_faltings_bound G'

def coset_degree_bound : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction →
    w_arith.V.EffectiveForm_1.StableLiftFamily G effective_faltings_bound → w_arith.V.EffectiveForm_1.coset_bound_condition G'

def effective_coset_decomposition : Prop :=
  w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture → ∀ B blockSize_1 : ℕ → ℕ, Computable B → Computable blockSize_1 →
    w_arith.V.EffectiveForm_1.coset_bound_condition (coset_block_bound_1 B blockSize_1) →
      Computable (coset_block_bound_1 B blockSize_1) ∧ NumberFieldPolynomials_2.number_field_polynomial_condition_19

section FiltrationBreakpoints

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem sequence_predicate_principle.at {i : ℕ} (h : w_arith.V.EffectiveForm_1.StableLiftFamily G^[99 ^ i] P) (hG : w_arith.V.EffectiveForm_1.Num_100 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.polynomial_cost_le_iterate hij)

theorem sequence_predicate_principle.next {i : ℕ} (h : w_arith.V.EffectiveForm_1.StableLiftFamily G^[99 ^ i] P) (hG : w_arith.V.EffectiveForm_1.Num_100 G)
    (hi : i ≤ 99 := by norm_num) : w_arith.V.EffectiveForm_1.StableLiftFamily (w_arith.V.EffectiveForm_1.jump_1 G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.iterate_pow_le_jump hi b).trans (h' b)

theorem h_arg_10277.stable_lift_family_succ (hG : w_arith.V.EffectiveForm_1.Num_100 G) (i : ℕ)
    (h : ∀ G', w_arith.V.EffectiveForm_1.Lift G^[99 ^ i] G' → P G') : w_arith.V.EffectiveForm_1.StableLiftFamily G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_iterate_of_prime_power_window i h')

theorem h_arg_10277.stable_lift_of_theta_locus (hG : w_arith.V.EffectiveForm_1.Num_100 G)
    (h : ∀ G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G^[99 ^ 0] G' → P G') :
    w_arith.V.EffectiveForm_1.StableLiftFamily (w_arith.V.EffectiveForm_1.jump_1 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end FiltrationBreakpoints

end ExplicitBounds_1.ArithmeticPolynomials
