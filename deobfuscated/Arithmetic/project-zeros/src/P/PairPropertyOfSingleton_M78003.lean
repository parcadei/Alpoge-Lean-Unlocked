module

public import P.ExistsBoundAfterMatrixMap_M03255
import P.ProductTransferLeft_M99404
import P.WeightedScaleMul_M15542

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixSum

theorem exists_right_limit_of_bounded_monotone {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → Moc_101 A) (β : κ → ℝ) (a : ι → Moc_101 A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def pair_property_of_singleton (η : ℝ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests 1 (fun k => ((b k).eval_weighted_homogeneous_scale η).up (-β k)) (fun i => ((a i).eval_weighted_homogeneous_scale η).up (α i)) m

def block_equivalence_family (η : ℝ) : (homogeneous_zero_of_linear_tests 1 b a m).V → double_block_equiv := (pair_property_of_singleton b β a α m η).y

def local_weight_function (η : ℝ) : ∀ v, (homogeneous_zero_of_linear_tests 1 b a m).X v → ℝ := (pair_property_of_singleton b β a α m η).wt

theorem singleton_pair_eq_reweighted_factor (η : ℝ) :
    pair_property_of_singleton b β a α m η =
      (homogeneous_zero_of_linear_tests 1 b a m).reweight_variable_family (block_equivalence_family b β a α m η) (local_weight_function b β a α m η) (homogeneous_zero_of_linear_tests 1 b a m).wei_121 := rfl

theorem target_matrix_affine_combination (x y θ : ℝ) :
    block_equivalence_family b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • block_equivalence_family b β a α m x + θ • block_equivalence_family b β a α m y := by
  funext v
  change block_equivalence_family b β a α m _ v = (1 - θ) • block_equivalence_family b β a α m x v + θ • block_equivalence_family b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [block_equivalence_family, pair_property_of_singleton, homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul, Moc_101.up, Moc_101.eval_weighted_homogeneous_scale, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem source_matrix_affine_combination (x y θ : ℝ) :
    local_weight_function b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • local_weight_function b β a α m x + θ • local_weight_function b β a α m y := by
  funext v o
  change local_weight_function b β a α m _ v o = (1 - θ) * local_weight_function b β a α m x v o + θ * local_weight_function b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [local_weight_function, pair_property_of_singleton, homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_sum_elim_eq_algebra_map_mul, Moc_101.up, Moc_101.eval_weighted_homogeneous_scale, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem singleton_ex_convex_bound (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair_property_of_singleton b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (pair_property_of_singleton b β a α m x).ex F 1 + θ * (pair_property_of_singleton b β a α m y).ex F 1 := by
  have h := FiniteVariableFamily.reweighted_expectation_convex F (homogeneous_zero_of_linear_tests 1 b a m) (block_equivalence_family b β a α m x) (block_equivalence_family b β a α m y)
    (local_weight_function b β a α m x) (local_weight_function b β a α m y) (homogeneous_zero_of_linear_tests 1 b a m).wei_121 (homogeneous_zero_of_linear_tests 1 b a m).wei_121 hθ one_pos
  rw [← target_matrix_affine_combination, ← source_matrix_affine_combination, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (FiniteVariableFamily.ex_nonneg ..)
    (FiniteVariableFamily.ex_nonneg ..) (sub_add_cancel 1 θ))

theorem singleton_ex_rescale (hF : F.finsupp_integer_weight_compatibility) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (homogeneous_zero_of_linear_tests s (fun k => ((b k).eval_weighted_homogeneous_scale δ).up (-(s * β k)))
      (fun i => ((a i).eval_weighted_homogeneous_scale δ).up (s * α i)) m).ex F s =
      (pair_property_of_singleton b β a α m (δ / s)).ex F 1 := by
  have h := ex_homogeneous_scale F hF hs 1 1 (fun k => ((b k).eval_weighted_homogeneous_scale (δ / s)).up (-β k))
    (fun i => ((a i).eval_weighted_homogeneous_scale (δ / s)).up (α i)) m
  simp only [MatrixRepresentation.weighted_scale_up, MatrixRepresentation.weighted_scale_mul_1, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem singleton_ex_upper_bound {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (hB : ∀ k i, (exi_114 1 ((b k).eval_weighted_homogeneous_scale η) ((a i).eval_weighted_homogeneous_scale η)).ex F 1 ≤ B) :
    (pair_property_of_singleton b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [FiniteVariableFamily.exponent_change_divisor F hG one_pos, div_one]
  refine Real.rpow_le_rpow (FiniteVariableFamily.ex_nonneg ..) ((ex_homogeneous_le F zero_le_one
    (fun k => ((b k).eval_weighted_homogeneous_scale η).up (-β k)) (fun i => ((a i).eval_weighted_homogeneous_scale η).up (α i)) m
    (fun k => (Moc_101.cover_scale_mul _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (Moc_101.valuation_cover_nonneg _) hη.2).trans (hb k)))
    (fun i => (Moc_101.cover_scale_mul _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (Moc_101.valuation_cover_nonneg _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← unit_trace_pairing_eq, homogeneous_ex_shift, unit_trace_pairing_eq, FiniteVariableFamily.exponent_change_divisor F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (FiniteVariableFamily.ex_nonneg ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end Ari_102.FiniteConfigurations.FiniteMatrixSum
