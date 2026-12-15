module
public import P.CoordinateMinor_M82343
public import P.InvariantSiegelFamily_M34407
public import P.CommonFormallyEtaleHypersurfaceChart_M67441
public import P.EtaleSolutionCombinedBound_M98778

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open AbcStatement_1 NumberField Height MvPolynomial Module
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def faltings_coset_bound_1 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → uniform_parameter_bounds d ι κ n s k (G k) (G k)

def projective_coset_condition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded_1 g 𝓜.dl ∧ height_polynomial_bound g 𝓜.W ∧
    (∀ f, height_polynomial_bound g (𝓜.el f)) ∧ ∀ β, Bounded_1 g (𝓜.P β)

def field_coordinate_bound_for_projective_data (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ProjectiveImageCriterion γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → projective_ideal_condition 𝓜 I → projective_ideal_condition_1 𝓜 I → projective_coset_condition g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          graded_configuration_bound I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 → eval_polynomial_mv_polynomial c t ϑ 𝓜.W = 0 → (∀ f, eval_nested_mv_polynomial c t 𝓜.dl * v f = eval_polynomial_mv_polynomial c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ adelic_height (fun β => (v (𝓜.normalized_coordinate_ratio β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            bounded_field_coordinates e (r * J) t

structure RationalShadowApproximation (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] RationalShadowApproximation.fintype

def RationalShadowApproximation.Pol_100 {σ : Type} (S : RationalShadowApproximation σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded_1 g (S.H j)) ∧ ∀ i, Bounded_1 g (S.R i)

def RationalShadowApproximation.EtaleSolution {σ F : Type} [Fintype σ] [Field F] (S : RationalShadowApproximation σ) (c : S.γ → F) (t : σ → F) : Prop :=
  polynomial_coordinate_family_condition S.U S.H c ∧ polynomial_coordinate_family_condition S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def RationalShadowApproximation.exists_embedding_transcendental_image {σ F : Type} (S : RationalShadowApproximation σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def coset_condition_genus (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, coordinate_minor x v (a w) ≠ 0) ∧ (∀ w, coordinate_minor x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b

def coset_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : RationalShadowApproximation σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → S.Pol_100 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent_1 ρ x v → S.EtaleSolution c (x ∘ .inl) → coset_condition_genus g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional_1 (G g) (x ∘ .inl) ∨ Exceptional_1 (G g) (S.exists_embedding_transcendental_image c (x ∘ .inl)) ∨
          bounded_field_coordinates (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def effective_faltings_coset_bound_candidate (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : RationalShadowApproximation σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Pol_100 g → S.EtaleSolution c t →
  (Exceptional_1 g (S.exists_embedding_transcendental_image c t) → ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (bounded_field_coordinates g r fun i : S.T => t i) → ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def exceptional_of_large_coset_height_sum (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent_1 ρ x v → coset_condition_genus g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → Exceptional_1 (G g) (x ∘ .inl)

def quot_of_size_height_bound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  Quo_100 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def effective_growth_condition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Bounded_1 g (ρ i)) → Tangent_1 ρ x v → (∀ v', Tangent_1 ρ x v' → v' = v) ∧ (∀ s l, Quo_100 (G g) x (v s l)) ∧
      ∀ I, Quo_100 (G g) x (coordinate_minor x v I)

def faltings_coset_bound (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def coset_bound_condition (G : ℕ → ℕ) : Prop := uniform_arithmetic_bounds_1 G (faltings_coset_bound G) ∧ NumberFieldPolynomials_2.degree_coefficient_bounds G (faltings_coset_bound G) ∧ exponent_growth_condition_1 G (faltings_coset_bound G) ∧
  height_bound_or_relation G G ∧ bombieri_lang_height_bounds_1 G (faltings_coset_bound G) ∧ bombieri_lang_height_bound_4 G (faltings_coset_bound G)

def baseBound_1 (B blockSize_1 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize_1 j) + 1) * (blockSize_1 j + 1)

def vojtaBound_1 (B blockSize_1 : ℕ → ℕ) : ℕ → ℕ := jump_1^[7] (baseBound_1 B blockSize_1)

def iterate_field_degree_condition : Prop := ∀ B blockSize_1 : ℕ → ℕ, polynomial_bound_condition B → block_size_condition blockSize_1 →
  Num_100 (baseBound_1 B blockSize_1) ∧ faltings_coset_bound_1 (baseBound_1 B blockSize_1)
def effective_coset_bound_of_lift : Prop := ∀ G G', Lift G G' → quot_of_size_height_bound G'
def effective_coset_transfer : Prop := ∀ G G', Lift G G' → effective_growth_condition_2 G'
def effective_coset_condition_4 : Prop := ∀ G G', Lift G G' → effective_faltings_coset_bound_candidate G'
def effective_bound_condition_9 : Prop := ∀ G G', theta_locus_at 3 G G' → Pol_100.EquivariantRadialContraction G'
def effective_faltings_coset_bound : Prop := ∀ G G', theta_locus_at 3 G G' → faltings_coset_bound_1 G → field_coordinate_bound_for_projective_data G'
def coset_growth_of_stable_lifts : Prop := ∀ G G', theta_locus_at 1 G G' → StableLiftFamily G Pol_100.EquivariantRadialContraction → StableLiftFamily G field_coordinate_bound_for_projective_data → coset_growth_condition G'
def effective_faltings_coset_bound_transfer : Prop := ∀ G G', theta_locus_at 2 G G' → effective_faltings_coset_bound_candidate G → coset_growth_condition G → exceptional_of_large_coset_height_sum G'
def uniform_faltings_coset_bound : Prop := ∀ G G', theta_locus_at 1 G G' → StableLiftFamily G Pol_100.EquivariantRadialContraction → StableLiftFamily G exceptional_of_large_coset_height_sum → coset_bound_condition G'

theorem effective_coset_bound_of_height (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (base : iterate_field_degree_condition) (next : effective_coset_condition_4) (size : effective_bound_condition_9) (gate : effective_faltings_coset_bound)
    (step : coset_growth_of_stable_lifts) (exists_supported_symplectic_reduction : effective_faltings_coset_bound_transfer) (independence_bounds_of_model_lifting_jump : uniform_faltings_coset_bound) {B blockSize_1 : ℕ → ℕ}
    (curve_equation_bounds : polynomial_bound_condition B) (pass : block_size_condition blockSize_1) : coset_bound_condition (vojtaBound_1 B blockSize_1) := by
  obtain ⟨h₀, hc⟩ := base B blockSize_1 curve_equation_bounds pass
  unfold vojtaBound_1
  generalize baseBound_1 B blockSize_1 = G at h₀ hc
  have up : ∀ i j, theta_locus_at i G (jump_1^[i + j] G) := (exists_bihomogeneous_coordinates _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Num_100 (jump_1^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (exists_bihomogeneous_coordinates _ ih).2.2.1
  have mid : ∀ i j, theta_locus_at j (jump_1^[i] G) (jump_1^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : coset_growth_condition (jump_1^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : effective_faltings_coset_bound_candidate (jump_1^[4] G) := next _ _ ((exists_bihomogeneous_coordinates _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact independence_bounds_of_model_lifting_jump _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => exists_supported_symplectic_reduction _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def effective_faltings_cosets_5 : Prop := bombieri_lang_height_conjecture → ∀ B blockSize_1 : ℕ → ℕ, Computable B → Computable blockSize_1 →
  coset_bound_condition (vojtaBound_1 B blockSize_1) → Computable (vojtaBound_1 B blockSize_1) ∧ NumberFieldPolynomials_2.number_field_polynomial_condition_19

def effective_coset_condition_5 : Prop := ∀ e C, bombieri_lang_height_bound_4 e C → parameter_fiber_height_bound_condition
def faltings_coset_bound_4 : Prop := ∀ e K, height_bound_or_relation e K → primitive_zero_sum_radical_bound

end w_arith.V.EffectiveForm_1
