module

public import P.FgAdjoinAndIsTranscendenceBasis_M32817

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
open Fin_101 int_102

variable {K : Type} [Field K] {M : Fin_101.{0} K} {κ : Type} [Fintype κ]

structure MonicPolynomialSystem (A : M.Sub κ) (c : ℝ) where
  N : Fin_101.{0} K
  rep : N.toint_102.W →ₗ[K] (κ → M.toint_102.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  lift_value_bounds : ∀ S, eta_100 (lift S) = c * eta_100 (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toint_102.admissible_endomorphisms, A.matrix_image_submodule t ≤ A →
    ∃ g : N.toint_102.admissible_endomorphisms, ∀ y, rep (g.1 y) = endomorphism_matrix_action t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev sq_le_sum_coeff_mul_sum_norm : Fin_101.{0} K := M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A ⊥ bot_le (rel_ne_top_of_generic_fiberwise _ _)

def valuation_tuple_comparison : (sq_le_sum_coeff_mul_sum_norm A).toint_102.W →ₗ[K] (κ → M.toint_102.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem mem_adjoin_root_of_map (y : (sq_le_sum_coeff_mul_sum_norm A).toint_102.W) : ∃ x : A.1, Submodule.Quotient.mk x = y := by
  exact Submodule.Quotient.mk_surjective _ y

theorem valuation_tuple_comparison_injective : Function.Injective (valuation_tuple_comparison A) := by
  rintro ⟨x⟩ ⟨_⟩ e
  exact congrArg _ (Subtype.ext e)

def integral_of_weighted_coordinates (S : M.Sub Unit) : (sq_le_sum_coeff_mul_sum_norm A).Sub Unit :=
  CompleteStrictRank.exists_residue_specialization bot_le (rel_ne_top_of_generic_fiberwise _ _) ((S.pow κ).exists_complementary_rank_minor Unit)

theorem lift_rank_eq_inf_rank (S : M.Sub Unit) : CompleteStrictRank.lift (integral_of_weighted_coordinates A S) = (S.pow κ ⊓ A).exists_complementary_rank_minor Unit := by
  have e : (S.pow κ).exists_complementary_rank_minor Unit ⊓ A.exists_complementary_rank_minor Unit = (S.pow κ ⊓ A).exists_complementary_rank_minor Unit :=
    Sub.ext fun x => by simp only [Sub.inf_val, Submodule.mem_inf, Sub.mem_swapped_product_iff, forall_and]
  rw [integral_of_weighted_coordinates, CompleteStrictRank.specialization_lift_eq, e, sup_eq_left.2 fun _ hx =>
    Sub.mem_swapped_product_iff.2 fun i => bot_le (a := S.pow κ ⊓ A) (Sub.mem_swapped_product_iff.1 hx i)]

theorem mem_coordinates_iff (S : M.Sub Unit) (y : Unit → (sq_le_sum_coeff_mul_sum_norm A).toint_102.W) :
    y ∈ (integral_of_weighted_coordinates A S).1 ↔ ∀ k, (fun _ : Unit => valuation_tuple_comparison A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := mem_adjoin_root_of_map A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have e : (fun p : Unit × κ => x.1 p.2) ∈ (CompleteStrictRank.lift (integral_of_weighted_coordinates A S)).1 ↔
      (fun _ : Unit => Submodule.Quotient.mk x) ∈ (integral_of_weighted_coordinates A S).1 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => x.2, h⟩⟩
  refine e.symm.trans ?_
  rw [lift_rank_eq_inf_rank, Sub.mem_swapped_product_iff]
  simp only [Sub.inf_val, Submodule.mem_inf, Sub.aeval_mem_submodule_pow, x.2, and_true, forall_const]
  rfl

theorem coordinate_multiplier_eq (S : M.Sub Unit) : eta_100 (integral_of_weighted_coordinates A S) = eta_100 (S.pow κ ⊓ A) := by
  rw [CompleteStrictRank.measure_eq_relative_rank, lift_rank_eq_inf_rank, RelativeSubmoduleMeasure.relation_replicate_eq_card_mul, Fintype.card_unit, Nat.cast_one, one_mul]
  rfl

theorem coordinate_map_equivariant_2 (t : Matrix κ κ M.toint_102.admissible_endomorphisms) (ht : A.matrix_image_submodule t ≤ A) :
    ∃ g : (sq_le_sum_coeff_mul_sum_norm A).toint_102.admissible_endomorphisms, ∀ y, valuation_tuple_comparison A (g.1 y) = endomorphism_matrix_action t (valuation_tuple_comparison A y) := by
  obtain ⟨g, hg⟩ := exists_induced_quotient_map bot_le t ht (by rintro _ ⟨x, rfl : x = 0, rfl⟩; exact map_zero _)
  exact ⟨g, by rintro ⟨x⟩; exact congrArg (valuation_tuple_comparison A) (hg x)⟩

theorem exists_evaluation_chart_point (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (MonicPolynomialSystem A c) := by
  refine ⟨{
    N := (sq_le_sum_coeff_mul_sum_norm A).small_range_specialization c hc
    rep := valuation_tuple_comparison A
    inj := valuation_tuple_comparison_injective A
    rep_mem := fun y => ?_
    lift := integral_of_weighted_coordinates A
    mem_lift := mem_coordinates_iff A
    lift_value_bounds := fun S => (Fin_101.bounded_ratio_of_smul _ c hc _).trans (by rw [coordinate_multiplier_eq])
    op := coordinate_map_equivariant_2 A }⟩
  obtain ⟨x, rfl⟩ := mem_adjoin_root_of_map A y
  exact x.2
end Construction

namespace MonicPolynomialSystem
variable {A : M.Sub κ} {c : ℝ} (Z : MonicPolynomialSystem A c)

theorem sum_infinite_places_comap (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' := by
  exact Sub.ext fun y => by simp only [Sub.inf_val, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem exists_uniform_witt_bound : Z.lift ⊤ = ⊤ := by
  exact Sub.ext fun y => by simp [Z.mem_lift]

theorem admissible_endomorphism_ext_1 {g g' : Z.N.toint_102.admissible_endomorphisms} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' := by
  exact Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem germ_error_bound (hc : 0 ≤ c) (S : M.Sub Unit) : eta_100 (Z.lift S) ≤ c * (Fintype.card κ * eta_100 S) := by
  rw [Z.lift_value_bounds, ← matrix_bounds_of_pow]
  exact mul_le_mul_of_nonneg_left (subspace_measure_strict_mono.monotone inf_le_left) hc

theorem card_mul_bound_le_lift (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * eta_100 S) ≤ eta_100 (Z.lift S) := by
  rw [Z.lift_value_bounds, ← matrix_bounds_of_pow]
  refine mul_le_mul_of_nonneg_left ((subspace_measure_strict_mono.monotone fun y hy =>
    (Sub.mem_map_reindex_iff (A := S.pow κ ⊓ A)).2
    ⟨Function.extend f y 0, ⟨Sub.aeval_mem_submodule_pow.2 fun k => ?_, hA _ fun k => Function.extend_apply' _ _ _⟩,
      funext (hf.extend_apply y 0)⟩).trans (map_size_le (complexity_select_option K f) _)) hc
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply]
    exact Sub.aeval_mem_submodule_pow.1 hy i
  · rw [Function.extend_apply' _ _ _ hk]
    exact S.1.zero_mem
end MonicPolynomialSystem

end Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
