module
public import P.FiniteSetWithZeroAndFinset_M97651
public import P.CoordinateTransitionCompatible_M63635
public import P.DisjointConjugateSupports_M50570
public import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
import P.LogAbsDiscrNonneg_M08139

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {d : ℕ}

structure WeightedTranslationFamily (s : WeightedBasisData) (d : ℕ) (Ω : Type) : Type 1 where
  eq_zero_of_grid_vanishing : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d
  X : Ω → ApproximateRootTranslations s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (dimension_degree_bound s.σ.g d) → (X o).K
  C : ∀ o, LocalPolynomialData eq_zero_of_grid_vanishing (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).PrescribedLocalNorms (J o) (e o)
  pow_mul_aeval_mem_graded : ∀ i, (fun o => (C o).π.coeff i) ∈ compatible_sections_subring (fun o => (X o).F) J
  weighted_phase_mem : ∀ i, (fun o => (C o).a i) ∈ compatible_sections_subring (fun o => (X o).F) J

abbrev WeightedTranslationFamily.dedekind_fiber {Ω : Type} (V : WeightedTranslationFamily s d Ω) : Type := compatible_sections_subring (fun o => (V.X o).F) V.J

abbrev WeightedTranslationFamily.value_1 {Ω : Type} (V : WeightedTranslationFamily s d Ω) (o : Ω) : V.dedekind_fiber →+* (V.X o).F :=
  compatible_sections_subring.value_1 o

structure LocalHeightFamily (hT : FramePoleHypotheses) (s : WeightedBasisData) (d : ℕ) (Ω : Type) : Type 1 extends WeightedTranslationFamily s d Ω where
  f : ∀ o, chart_finite_index s.σ.g → (X o).K
  lam : Ω → chart_finite_index s.σ.g → ℝ
  local_log_height : ℕ
  eventually_transfer_to_alg_closed_fields : ℝ
  reduced : ∀ o (k : ValuationUnitChart s.σ.g), WeightedLatticeBasis ((X o).exists_etale_factorization_1 k.1) (((C o).presentation_relation hT).dis_101 ((X o).exists_etale_factorization_1 k.1) k.1)
    (((C o).presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) (local_log_height * ((discr (X o).F).natAbs : ℝ) ^ local_log_height) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, BoundedNormalizedSections X J e (eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) i.1.1 fun o => f o i
  eventually_lambda_pos : ∀ o i, 0 < lam o i
  log_lambda_le : ∀ o i, |Real.log (lam o i)| ≤ eventually_transfer_to_alg_closed_fields * J o

theorem ApproximateRootTranslations.one_le_prod_max_abs_1 {g : ℕ} (X : ApproximateRootTranslations g d) : 1 ≤ X.size :=
  one_le_prime_set_weight _

theorem ApproximateRootTranslations.number_field_log_bound_le_size {g : ℕ} (X : ApproximateRootTranslations g d) : w_arith.translated_modular_norm.number_field_log_bound X.F ≤ X.size :=
  log_discr_le_prime_weight _

theorem WeightedTranslationFamily.one_le_log_norm_discr_sum {Ω : Type} (V : WeightedTranslationFamily s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).one_le_prod_max_abs_1.trans (V.size_le o)

theorem le_one_mul_max (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def compatible_sections_subring.compatible_sections_reindex {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    compatible_sections_subring F H →+* compatible_sections_subring (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), compatible_sections_subring.height_bound_reindex φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pair_generated_subring.height_bound_reindex {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ pair_generated_subring F H x y) :
    (fun o => w (φ o)) ∈ pair_generated_subring (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := compatible_sections_subring.compatible_sections_reindex (F := F) φ C hH
  have exi_115 : ∀ (R : (compatible_sections_subring F H)[X][Y]) o, eval_section_pair (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = eval_section_pair x y (φ o) R := fun R o => by
    simp only [eval_section_eq_aeval_aeval, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [exi_115, exi_115]; exact h (φ o)⟩
theorem BoundedNormalizedSections.exi_108 {g : ℕ} {Ω Ω' : Type} {X : Ω → ApproximateRootTranslations g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (dimension_degree_bound g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : BoundedNormalizedSections X J e la k t) (φ : Ω' → Ω) :
    BoundedNormalizedSections (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), pair_generated_subring.height_bound_reindex φ 1 (fun _ => le_one_mul_max _) h.bounded⟩

def WeightedTranslationFamily.exi_108 {Ω Ω' : Type} (V : WeightedTranslationFamily s d Ω) (φ : Ω' → Ω) : WeightedTranslationFamily s d Ω' where
  eq_zero_of_grid_vanishing := V.eq_zero_of_grid_vanishing
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  pow_mul_aeval_mem_graded i := compatible_sections_subring.height_bound_reindex (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => le_one_mul_max _) (V.pow_mul_aeval_mem_graded i)
  weighted_phase_mem i := compatible_sections_subring.height_bound_reindex (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => le_one_mul_max _) (V.weighted_phase_mem i)

def LocalHeightFamily.exi_108 {hT : FramePoleHypotheses} {Ω Ω' : Type} (V : LocalHeightFamily hT s d Ω) (φ : Ω' → Ω) :
    LocalHeightFamily hT s d Ω' where
  toWeightedTranslationFamily := V.toWeightedTranslationFamily.exi_108 φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  local_log_height := V.local_log_height
  eventually_transfer_to_alg_closed_fields := V.eventually_transfer_to_alg_closed_fields
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).exi_108 φ
  eventually_lambda_pos o := V.eventually_lambda_pos (φ o)
  log_lambda_le o := V.log_lambda_le (φ o)

structure WeightedBasisData.SeparatedBasisData (s : WeightedBasisData) : Prop where
  fil_101 : s.β.CountingScaleBounds
  scaled_box_comparison : s.β.DisjointConjugateSupports
  injective : Function.Injective (Sum.elim (fun exists_alg_equiv_of_fixed_values : s.σ.Γ × Fin 3 => s.σ.s exists_alg_equiv_of_fixed_values.1 exists_alg_equiv_of_fixed_values.2) s.basis)
  ne : ∀ l i, s.β.exceptional_coordinate_triple l ≠ s.basis i

end w_arith.scalar_extension_condition_1
