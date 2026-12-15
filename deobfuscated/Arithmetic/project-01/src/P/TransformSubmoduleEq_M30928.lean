module

public import P.OneLeRelationPrimePow_M19143

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures
open Fin_101 int_102

section CompleteStrictRank
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_image_galois_connection (t : Matrix κ ι M.toint_102.admissible_endomorphisms) :
    GaloisConnection (Sub.matrix_image_submodule t : M.Sub ι → M.Sub κ) (Sub.transform_submodule_1 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem rank_le_sup_rank (f : M.toint_102.admissible_endomorphisms) {A F : M.Sub ι} (h : F ≤ Sub.transform_submodule_2 f ⊥) :
    eta_100 (A.transform_submodule f : M.Sub ι) + eta_100 F ≤ eta_100 (A ⊔ F) := by
  rw [submodule_measure_eq_image_add_kernel f (A ⊔ F)]
  exact add_le_add (subspace_measure_strict_mono.monotone ((Sub.transform_submodule_galois_connection f).monotone_l le_sup_left))
    (subspace_measure_strict_mono.monotone (le_inf le_sup_right h))

theorem intersection_rank_difference (t : Matrix κ ι M.toint_102.admissible_endomorphisms) (A : M.Sub ι) (B : M.Sub κ) :
    eta_100 (A.matrix_image_submodule t ⊔ B : M.Sub κ) - eta_100 B = eta_100 A - eta_100 (A ⊓ B.transform_submodule_1 t) := by
  have h := congrArg ENNReal.toReal (M.relative_measure_image_sup t A B)
  rw [rel_to_real_eq_sub, rel_to_real_eq_sub, Con_101.rel, Con_101.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem transform_le_matrix_image (t : Matrix Unit ι M.toint_102.admissible_endomorphisms) (U : M.Sub Unit) (i : ι) :
    U.transform_submodule (t () i) ≤ (U.pow ι).matrix_image_submodule t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.aeval_mem_submodule_pow.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [endomorphism_matrix_apply, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end CompleteStrictRank

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ)

theorem transform_top_eq_top (f : S.m.N.toint_102.admissible_endomorphisms) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule f = Sub.transform_submodule (f * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t)) ⊤ := (Sub.transform_submodule_mul _ _ _).symm

theorem measure_difference_le_transform {a : PolynomialElimination_2.Mat_100 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤
      eta_100 (((S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))).transform_submodule (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)))) := by
  rw [← Sub.transform_submodule_mul, transform_top_eq_top, S.frame_eval_monomial, ← transform_top_eq_top]
  have h₁ := submodule_measure_eq_image_add_kernel (S.h.μ (MvPolynomial.monomial a 1)) (S.one_le_valuation_of_integral_ratios t)
  have h₂ := subspace_measure_strict_mono.monotone (inf_le_inf_left (S.one_le_valuation_of_integral_ratios t) (S.monomial_image_le_local_bound h))
  linarith

theorem transform_submodule_eq (𝒜 : Finset (PolynomialElimination_2.Mat_100 dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    𝒜.card * (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) ≤
      eta_100 (𝒜.sup fun a => (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (PolynomialElimination_2.affineHeight_1 (dep := dep) S.p) with
  | empty => simp [bottom_weight_eq_zero]
  | insert a s is_unit_of_invertible_change stable_subspace_of_commuting_span ih =>
    have kill : (s.sup fun a' => (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.transform_submodule_2 (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.transform_submodule_galois_connection _ _ _).1 <| by
      rw [← Sub.transform_submodule_mul, transform_top_eq_top, S.translated_frame_monomial_identity (ne_of_mem_of_not_mem ha' is_unit_of_invertible_change) (stable_subspace_of_commuting_span a' ha'), Sub.transform_zero]
    have h₁ := rank_le_sup_rank (A := (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := measure_difference_le_transform S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem is_unit_of_invertible_change, Nat.cast_succ]
    linarith

theorem monomial_transform_bound (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : PolynomialElimination_2.Mat_100 dep}
    (ha : PolynomialElimination_2.weighted_span_value S.p 1 a < S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∑ β, S.bounded_complexity_of_uniform_implication d β < S.P.N - 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep)} := by
  refine (S.weighted_span_value_congr a t).trans (S.m.a.G.span_mono_of_nonzero_mem ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.bounded_complexity_of_uniform_implication d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.mem_cell_iff_scaled_bounds.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (one_le_relation_prime_pow S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← weighted_span_value_one, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 8 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.eight_le_delta (Nat.cast_nonneg _)
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  show ∑ β, S.bounded_complexity_of_uniform_implication d β < _
  linarith

theorem valuation_rank_difference (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).ncard *
        (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) + eta_100 (S.m.lift (S.X.Pol_101 S.P)) ≤
      eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) : S.m.N.Sub Unit) := by
  have fin := affine_open_field_points (one_le_relation_prime_pow S) 0 0 (S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)
  have linear_functional_bound_of_thresholds : 0 ≤ 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ := by have := S.eight_le_delta; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition := fun a ha β => by
    have h₁ := (domain_coordinates_bounded _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (one_le_relation_prime_pow S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ ≤ S.bounded_range_condition := (sub_le_self _ linear_functional_bound_of_thresholds).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (one_le_relation_prime_pow S β)))
  have lead := transform_submodule_eq S t _ small
  set F := fin.toFinset.sup fun a => (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row := Finset.sup_le fun a ha =>
    transform_le_matrix_image S.relation_witness_row _ ⟨a, (mem_homogeneous_system_iff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have mab_100 := Finset.sup_le fun a ha => monomial_transform_bound S t ht (mem_homogeneous_system_iff.1 (fin.mem_toFinset.1 ha))
  have exists_uniform_weight_relation : F ⊓ S.m.lift (S.X.Pol_101 S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf mab_100 S.lift_le_complexity_filtration).trans ?_
    rw [← MonodromySubspaceConditions.subspace_intersection_formula, ← S.m.a.G.generated_empty_eq_bot]
    exact S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := weight_sup_add_weight_inf F (S.m.lift (S.X.Pol_101 S.P))
  have mono := subspace_measure_strict_mono.monotone (sup_le_sup_right inside (S.m.lift (S.X.Pol_101 S.P)))
  rw [exists_uniform_weight_relation, bottom_weight_eq_zero] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures
