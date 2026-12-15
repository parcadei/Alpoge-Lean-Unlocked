module

public import P.DerivationFinsetProd_M34255

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies
open Flat (half_support_integral)

theorem coordinate_weight_pos_1 (j : ℕ) : 0 < det_scaled_evaluations_eq_smul j := Real.sqrt_pos.2 (by positivity)

theorem coefficient_vector_sq (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_linear_coefficient_zero : Tendsto det_scaled_evaluations_eq_smul atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def exists_common_exceptional_integer (j : ℕ) : ℝ := √(det_scaled_evaluations_eq_smul j)

theorem exceptional_integer_positive (j : ℕ) : 0 < exists_common_exceptional_integer j := Real.sqrt_pos.2 (coordinate_weight_pos_1 j)

theorem exceptional_integer_tendsto_zero : Tendsto exists_common_exceptional_integer atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_linear_coefficient_zero.sqrt

theorem eventually_neg_bound_le_mul (x : ℝ) : ∀ᶠ j in atTop, -exists_common_exceptional_integer j ≤ x * det_scaled_evaluations_eq_smul j := by
  have h : Tendsto (fun j => x * exists_common_exceptional_integer j) atTop (𝓝 0) := by simpa using exceptional_integer_tendsto_zero.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : exists_common_exceptional_integer j * exists_common_exceptional_integer j = det_scaled_evaluations_eq_smul j := Real.mul_self_sqrt (coordinate_weight_pos_1 j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (exists_common_exceptional_integer j)]
  exact mul_le_mul_of_nonneg_right hj (exceptional_integer_positive j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def euclidean_coordinate_weight (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * det_scaled_evaluations_eq_smul j

def polynomial_expression_bound_map_of_monomials (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := det_scaled_evaluations_eq_smul j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def local_transfer_at (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : Moc_101 (LogarithmicProductDecomposition (n j)) :=
  block_valuation_transfer (n j) (derivation_finset_prod (exists_common_exceptional_integer j)) (affine_relation_system_and (euclidean_coordinate_weight e j ξ)) (-polynomial_expression_bound_map_of_monomials n e j ξ - exists_common_exceptional_integer j / 2 * Real.log (Fintype.card (LogarithmicProductDecomposition (n j))))

theorem logarithmic_product_estimate (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (local_transfer_at n e ξ j).up h =
    block_valuation_transfer (n j) (derivation_finset_prod (exists_common_exceptional_integer j)) (affine_relation_system_and (euclidean_coordinate_weight e j ξ))
      (-polynomial_expression_bound_map_of_monomials n e j ξ + h - exists_common_exceptional_integer j / 2 * Real.log (Fintype.card (LogarithmicProductDecomposition (n j)))) :=
  congrArg (block_valuation_transfer (n j) (derivation_finset_prod (exists_common_exceptional_integer j)) (affine_relation_system_and (euclidean_coordinate_weight e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem binary_lattice_limit : binary_lattice_criterion atTop (local_transfer_at n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : double_block_equiv)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => exists_common_exceptional_integer j + (∑ r, |ξ r / √(e r)|) * det_scaled_evaluations_eq_smul j) atTop (𝓝 0) := by
    simpa using exceptional_integer_tendsto_zero.add (tendsto_linear_coefficient_zero.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => Moc_101.valuation_cover_nonneg _) (fun j => ?_) hlim
  have : Nonempty (local_transfer_at n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * det_scaled_evaluations_eq_smul j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (coordinate_weight_pos_1 j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (exceptional_integer_positive j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (coordinate_weight_pos_1 j).le
    rw [euclidean_coordinate_weight, abs_mul, abs_of_pos (coordinate_weight_pos_1 j)]
    linarith [exceptional_integer_positive j]

theorem affine_relation_system_add (j : ℕ) (ξ coordinate_values : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    affine_relation_system_and (euclidean_coordinate_weight e j ((1 - θ) • ξ + θ • coordinate_values)) = (1 - θ) • affine_relation_system_and (euclidean_coordinate_weight e j ξ) + θ • affine_relation_system_and (euclidean_coordinate_weight e j coordinate_values) := by
  funext r
  ext i
  fin_cases i
  · simp [affine_relation_system_and, euclidean_coordinate_weight]
    ring
  · simp [affine_relation_system_and]

theorem linear_fraction_generators_add (j : ℕ) (ξ coordinate_values : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    polynomial_expression_bound_map_of_monomials n e j ((1 - θ) • ξ + θ • coordinate_values) = (1 - θ) * polynomial_expression_bound_map_of_monomials n e j ξ + θ * polynomial_expression_bound_map_of_monomials n e j coordinate_values := by
  simp only [polynomial_expression_bound_map_of_monomials, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem affine_relation_interpolation (j : ℕ) (ξ coordinate_values : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (local_transfer_at n e ((1 - θ) • ξ + θ • coordinate_values) j).up ((1 - θ) * h + θ * h') =
      block_valuation_transfer (n j) (derivation_finset_prod (exists_common_exceptional_integer j)) ((1 - θ) • affine_relation_system_and (euclidean_coordinate_weight e j ξ) + θ • affine_relation_system_and (euclidean_coordinate_weight e j coordinate_values))
        ((1 - θ) * ((local_transfer_at n e ξ j).up h).wei_121 + θ * ((local_transfer_at n e coordinate_values j).up h').wei_121) := by
  rw [logarithmic_product_estimate, logarithmic_product_estimate, logarithmic_product_estimate, affine_relation_system_add, linear_fraction_generators_add]
  congr 1
  simp only [block_valuation_transfer]
  ring

def tag_angle_condition (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem tag_angle_self (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : tag_angle_condition θ a a a :=
  Tag.ext (by module) (by ring)

theorem convex_matrix_estimate {𝒰 : Filter ℕ} [𝒰.NeBot] {r : FinitelyGeneratedRelAlgClosedBase _ _} (hr : flat_valuation_transfer F 𝒰 1 (local_transfer_at n e) (local_transfer_at n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' h_loc_472 : κ → Tag _} {a a' h_loc_12206 : ι → Tag _} (hb : ∀ k, tag_angle_condition θ (b k) (b' k) (h_loc_472 k))
    (ha : ∀ i, tag_angle_condition θ (a i) (a' i) (h_loc_12206 i)) :
    (r.N h_loc_472 h_loc_12206 m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr h_loc_472 h_loc_12206 m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have height_bihomogeneous_le := funext fun k => (congrArg₂ (fun ζ h => (local_transfer_at n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (h_loc_472 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (affine_relation_interpolation n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (local_transfer_at n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (h_loc_12206 i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (affine_relation_interpolation n e j _ _ _ _ θ)
  rw [height_bihomogeneous_le, hcol]
  exact convex_interpolation_estimate F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem eventually_scale_pos : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_exponential_integral (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * det_scaled_evaluations_eq_smul j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have scaled_root_bound : Tendsto (fun j => √(1 ^ 2 + (d * det_scaled_evaluations_eq_smul j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_linear_coefficient_zero.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div scaled_root_bound two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * det_scaled_evaluations_eq_smul j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * det_scaled_evaluations_eq_smul j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * det_scaled_evaluations_eq_smul j) ^ 2) = s at hsq
  rw [mul_pow, coefficient_vector_sq] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem exponential_moment_tendsto (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (exi_114 1 (local_transfer_at n e ζ j) (local_transfer_at n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_exponential_integral hn r (ξ r / √(e r) - ζ r / √(e r))
  have com_102 : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [com_102] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [eventually_scale_pos he hn, eventually_all.2 fun r => eventually_neg_bound_le_mul (ξ r / √(e r)),
    eventually_all.2 fun r => eventually_neg_bound_le_mul (ζ r / √(e r))] with j hpos hξ hζ
  have height_linear_forms_le : ∀ x : ℝ, (!₂[x, 0] : double_block_equiv) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have h_loc_8671 : ∀ r, half_support_integral ![derivation_finset_prod (exists_common_exceptional_integer j), affine_relation_system_and (euclidean_coordinate_weight e j ξ) r, derivation_finset_prod (exists_common_exceptional_integer j) + !₂[0, 1], affine_relation_system_and (euclidean_coordinate_weight e j ζ) r + !₂[0, 1]] =
      (euclidean_coordinate_weight e j ξ r + euclidean_coordinate_weight e j ζ r + 2 * exists_common_exceptional_integer j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * det_scaled_evaluations_eq_smul j) ^ 2)) / 2 := fun r => by
    rw [derivation_finset_prod, affine_relation_system_and, affine_relation_system_and, height_linear_forms_le, height_linear_forms_le, euclidean_coordinate_weight, euclidean_coordinate_weight, half_support_integral_trapezoid (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [local_transfer_at, local_transfer_at, exponential_product_formula F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_product_eq_sum_log hpos]
  simp only [h_loc_8671, polynomial_expression_bound_map_of_monomials, euclidean_coordinate_weight, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem rational_tag_relation {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : FinitelyGeneratedRelAlgClosedBase _ _} (hr : flat_valuation_transfer F 𝒰 1 (local_transfer_at n e) (local_transfer_at n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (homogeneous_zero_of_linear_tests 1 (fun k => (product_index_transfer (n j) j (b k).c).up (-(b k).h))
      (fun i => (product_index_transfer (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have product_index_transfer : ∀ (ξ : Fin q → ℝ) j h, (local_transfer_at n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      block_valuation_transfer (n j) (derivation_finset_prod (exists_common_exceptional_integer j)) (affine_relation_system_and fun i => ξ i * det_scaled_evaluations_eq_smul j) (-(det_scaled_evaluations_eq_smul j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        exists_common_exceptional_integer j / 2 * Real.log (Fintype.card (LogarithmicProductDecomposition (n j)))) := fun ξ j h => by
    have h_loc_16477 : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [logarithmic_product_estimate]
    unfold euclidean_coordinate_weight polynomial_expression_bound_map_of_monomials
    simp only [h_loc_16477]
  simp only [one_mul, Function.comp_apply, Tag.map, product_index_transfer] at hL
  have h_loc_3226 : Tendsto (fun j => Real.exp (-(exists_common_exceptional_integer j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((exceptional_integer_tendsto_zero.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((eventually_scale_pos he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (LogarithmicProductDecomposition (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    nonnegative_decomposition_estimate F (n := n j) m (fun k i => (b k).c i * det_scaled_evaluations_eq_smul j)
      (fun k => -(det_scaled_evaluations_eq_smul j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * det_scaled_evaluations_eq_smul j)
      (fun k => -(det_scaled_evaluations_eq_smul j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (exceptional_integer_positive j)
      (fun k i => mul_nonneg (hb k i) (coordinate_weight_pos_1 j).le) fun k i => mul_nonneg (ha k i) (coordinate_weight_pos_1 j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul h_loc_3226) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
