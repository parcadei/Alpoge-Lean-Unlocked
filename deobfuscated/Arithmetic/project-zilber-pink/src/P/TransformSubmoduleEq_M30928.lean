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
  have h₁ := submodule_measure_eq_image_add_kernel f (A ⊔ F)
  have h₂ := subspace_measure_strict_mono.monotone ((Sub.transform_submodule_galois_connection f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := subspace_measure_strict_mono.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.transform_submodule_2 f ⊥)
  linarith

theorem intersection_rank_difference (t : Matrix κ ι M.toint_102.admissible_endomorphisms) (A : M.Sub ι) (B : M.Sub κ) :
    eta_100 (A.matrix_image_submodule t ⊔ B : M.Sub κ) - eta_100 B = eta_100 A - eta_100 (A ⊓ B.transform_submodule_1 t) := by
  have h := congrArg ENNReal.toReal (RelativeSubmoduleMeasure.relative_measure_image_sup _ t A B)
  rwa [rel_to_real_eq_sub, rel_to_real_eq_sub, Con_101.rel, Con_101.rel, inf_eq_right.2 le_sup_right] at h

theorem transform_le_matrix_image (t : Matrix Unit ι M.toint_102.admissible_endomorphisms) (U : M.Sub Unit) (i : ι) :
    U.transform_submodule (t () i) ≤ (U.pow ι).matrix_image_submodule t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.aeval_mem_submodule_pow.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [endomorphism_matrix_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end CompleteStrictRank

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)
  (t : PolynomialElimination_2.RelationTerm dep → ℕ)

theorem transform_top_eq_top (f : S.m.N.toint_102.admissible_endomorphisms) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule f = Sub.transform_submodule (f * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t)) ⊤ :=
  (Sub.transform_submodule_mul f _ ⊤).symm

theorem measure_difference_le_transform {a : PolynomialElimination_2.Mat_100 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) ≤
      eta_100 (((S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))).transform_submodule
        (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)))) := by
  rw [← Sub.transform_submodule_mul, transform_top_eq_top, S.frame_eval_monomial, ← transform_top_eq_top]
  have h₁ := submodule_measure_eq_image_add_kernel (S.h.μ (MvPolynomial.monomial a 1)) (S.one_le_valuation_of_integral_ratios t)
  have h₂ := subspace_measure_strict_mono.monotone (inf_le_inf_left (S.one_le_valuation_of_integral_ratios t) (S.monomial_image_le_local_bound h))
  linarith

theorem transform_submodule_eq (𝒜 : Finset (PolynomialElimination_2.Mat_100 dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    𝒜.card * (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) ≤
      eta_100 (𝒜.sup fun a => (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (PolynomialElimination_2.affineHeight_1 S.p) with
  | empty => simp [bottom_weight_eq_zero]
  | x_2 => infer_instance
  | insert a 𝒜 ha stable_subspace_of_commuting_span ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (rank_le_sup_rank (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.transform_submodule_galois_connection _ _ _).1 (by rw [← Sub.transform_submodule_mul, transform_top_eq_top,
        S.translated_frame_monomial_identity (by rintro rfl; exact ha ha') (stable_subspace_of_commuting_span a' ha') t, Sub.transform_zero])))
    linarith [measure_difference_le_transform S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem monomial_transform_bound (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : PolynomialElimination_2.Mat_100 dep}
    (ha : PolynomialElimination_2.weighted_span_value S.p 1 a <
      S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∑ β, S.bounded_complexity_of_uniform_implication d β < S.P.N - 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep)} := by
  refine (S.weighted_span_value_congr a t).trans (S.m.a.G.span_mono_of_nonzero_mem fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.bounded_complexity_of_uniform_implication d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.mem_cell_iff_scaled_bounds.1 hd) β).2
      have h₂ := (div_le_one (by linarith [one_le_relation_prime_pow S β])).2 (one_le_relation_prime_pow S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← weighted_span_value_one, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.eight_le_delta)]

theorem valuation_rank_difference (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).ncard *
        (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) + eta_100 (S.m.lift (S.X.Pol_101 S.P)) ≤
      eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.eight_le_delta, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep))]
  have fin := affine_open_field_points (fun β => one_le_relation_prime_pow S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (domain_coordinates_bounded _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.bounded_range_condition : ℝ) := Nat.le_ceil _
    have hp := one_le_relation_prime_pow S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.bounded_range_condition by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => mem_homogeneous_system_iff.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row := Finset.sup_le fun a ha =>
    transform_le_matrix_image S.relation_witness_row _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => monomial_transform_bound S t ht (deg a ha))
    S.lift_le_complexity_filtration).trans ((S.m.a.G.subspace_intersection_formula _ _).symm.le.trans ((S.m.a.G.span_mono_of_nonzero_mem fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.generated_empty_eq_bot.le)))
  have h₁ := weight_sup_add_weight_inf F (S.m.lift (S.X.Pol_101 S.P))
  have h₂ := subspace_measure_strict_mono.monotone (sup_le_sup_right inside (S.m.lift (S.X.Pol_101 S.P)))
  have h₃ := transform_submodule_eq S t _ low
  rw [meet, bottom_weight_eq_zero] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialCoefficientMeasures
