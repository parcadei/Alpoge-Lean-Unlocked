module
public import P.PolynomialSizeBounds_M51912

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
open AbcStatement_1 NumberField MvPolynomial Module

def CutOutInWeight_1 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), polynomial_coordinate_family_condition T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    polynomial_coordinate_family_condition (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def IterateUpperBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : RationalShadowApproximation σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) → S.Pol_100 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent_1 ρ x v → S.EtaleSolution c (x ∘ .inl) → coset_condition_genus g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional_1 (G g) (x ∘ .inl) ∨ ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def effective_coset_of_cut_out_in_weight : Prop := CutOutInWeight_1 → effective_coset_condition_4
def finite_log_condition_2 : Prop := ∀ G G', theta_locus_at 1 G G' → effective_faltings_coset_bound_candidate G → coset_growth_condition G → IterateUpperBound G'
def intermediate_field_degree_condition_8 : Prop := ∀ G G', theta_locus_at 1 G G' → IterateUpperBound G → exceptional_of_large_coset_height_sum G'

theorem effective_faltings_cosets_of_bounds (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (level : finite_log_condition_2) (final : intermediate_field_degree_condition_8) : effective_faltings_coset_bound_transfer :=
  fun G _ h next step => final _ _ ((exists_bihomogeneous_coordinates G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
