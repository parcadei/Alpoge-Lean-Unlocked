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
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → Moc_101 A) (β : κ → ℝ) (a : ι → Moc_101 A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def pair_property_of_singleton (η : ℝ) : FiniteVariableFamily := homogeneous_zero_of_linear_tests 1 (fun k => ((b k).eval_weighted_homogeneous_scale η).up (-β k)) (fun i => ((a i).eval_weighted_homogeneous_scale η).up (α i)) m

def block_equivalence_family (η : ℝ) : (homogeneous_zero_of_linear_tests 1 b a m).V → double_block_equiv := (pair_property_of_singleton b β a α m η).y

def local_weight_function (η : ℝ) : ∀ v, (homogeneous_zero_of_linear_tests 1 b a m).X v → ℝ := (pair_property_of_singleton b β a α m η).wt

theorem singleton_pair_eq_reweighted_factor (η : ℝ) :
    pair_property_of_singleton b β a α m η = (homogeneous_zero_of_linear_tests 1 b a m).reweight_variable_family (block_equivalence_family b β a α m η) (local_weight_function b β a α m η) (homogeneous_zero_of_linear_tests 1 b a m).wei_121 := rfl

theorem target_matrix_affine_combination (x y θ : ℝ) :
    block_equivalence_family b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • block_equivalence_family b β a α m x + θ • block_equivalence_family b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : double_block_equiv) + !₂[0, 1] = (1 - θ) • ((0 : double_block_equiv) + !₂[0, 1]) + θ • ((0 : double_block_equiv) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : double_block_equiv) = (1 - θ) • (0 : double_block_equiv) + θ • (0 : double_block_equiv)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem source_matrix_affine_combination (x y θ : ℝ) :
    local_weight_function b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • local_weight_function b β a α m x + θ • local_weight_function b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem singleton_ex_convex_bound (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair_property_of_singleton b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (pair_property_of_singleton b β a α m x).ex F 1 + θ * (pair_property_of_singleton b β a α m y).ex F 1 := by
  have h := FiniteVariableFamily.reweighted_expectation_convex F (homogeneous_zero_of_linear_tests 1 b a m) (block_equivalence_family b β a α m x) (block_equivalence_family b β a α m y) (local_weight_function b β a α m x)
    (local_weight_function b β a α m y) (homogeneous_zero_of_linear_tests 1 b a m).wei_121 (homogeneous_zero_of_linear_tests 1 b a m).wei_121 hθ one_pos
  rw [← target_matrix_affine_combination, ← source_matrix_affine_combination, ← add_mul, sub_add_cancel, one_mul, ← singleton_pair_eq_reweighted_factor, ← singleton_pair_eq_reweighted_factor, ← singleton_pair_eq_reweighted_factor] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (FiniteVariableFamily.ex_nonneg ..)
    (FiniteVariableFamily.ex_nonneg ..) (sub_add_cancel ..))

theorem singleton_ex_rescale (hF : F.finsupp_integer_weight_compatibility) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (homogeneous_zero_of_linear_tests s (fun k => ((b k).eval_weighted_homogeneous_scale δ).up (-(s * β k))) (fun i => ((a i).eval_weighted_homogeneous_scale δ).up (s * α i)) m).ex F s =
      (pair_property_of_singleton b β a α m (δ / s)).ex F 1 := by
  rw [pair_property_of_singleton, ← ex_homogeneous_scale F hF hs 1 1]
  simp only [MatrixRepresentation.weighted_scale_up, MatrixRepresentation.weighted_scale_mul_1, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem trace_ex_shift (s G c d : ℝ) (t u : Moc_101 A) :
    (exi_114 s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (exi_114 s t u).ex F G := by
  rw [← unit_trace_pairing_eq, ← unit_trace_pairing_eq, homogeneous_ex_shift]

theorem singleton_ex_upper_bound {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (hB : ∀ k i, (exi_114 1 ((b k).eval_weighted_homogeneous_scale η) ((a i).eval_weighted_homogeneous_scale η)).ex F 1 ≤ B) :
    (pair_property_of_singleton b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have h_loc_1568 (e : Moc_101 A) (he : e.inv_product_pos_and_le_inv_mul_pow ≤ R) (c : ℝ) : ((e.eval_weighted_homogeneous_scale η).up c).inv_product_pos_and_le_inv_mul_pow ≤ R :=
    (e.cover_scale_mul hη.1.le).trans_le ((mul_le_of_le_one_left e.valuation_cover_nonneg hη.2).trans he)
  rw [FiniteVariableFamily.exponent_change_divisor F hG one_pos, div_one]
  refine Real.rpow_le_rpow (FiniteVariableFamily.ex_nonneg ..) ?_ hG.le
  refine (ex_homogeneous_le F zero_le_one _ _ m (fun k => h_loc_1568 _ (hb k) _) (fun i => h_loc_1568 _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [trace_ex_shift, FiniteVariableFamily.exponent_change_divisor F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (FiniteVariableFamily.ex_nonneg ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end Ari_102.FiniteConfigurations.FiniteMatrixSum
