module

public import P.StableUnderFiberExtension_M54745
import P.IndependenceBoundsOfModelLiftingJump_M35848
import P.AdjointRelationOfTraceSqEq_M88747

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone ResidueDistributions

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def homogeneous_frobenius_lift (ζ : IndependentSum W n) (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def ad_sq_sub_two_i_smul_ad_eq_zero (ζ : IndependentSum W n) (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem frobenius_lift_pair_eq (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) :
    homogeneous_frobenius_lift ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem adjoint_expression_eq_eval (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) : ad_sq_sub_two_i_smul_ad_eq_zero ζ E = ζ E (independence_bounds_of_model_lifting_jump n ![2, 1]) := rfl
private theorem adjoint_norm_sq_eq_five_mul (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← pairing_self_eq_norm_sq, adjoint_expression_eq_eval, pairing_jump_eq_weighted_sum h hE]
  norm_num

theorem uniformization_residue_estimate (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    let hP := perfect_field_interpolant p (integral_block_form _) (homogeneous_frobenius_lift ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) ^ 2 ≤ 5 * (n * κ) - MetricCone.isi_100 hP ^ 2 := by
  intro hP
  have three := triple_pairing_identity W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : ad_sq_sub_two_i_smul_ad_eq_zero ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [zeta_add_eq_jump h hE, ← zeta_single h hE, ← h.add E _ _ hE, ← lifting_jump_add, adjoint_expression_eq_eval]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zeta_add_absorption h (uniformization_pair_of_ne.1 hE), ← frobenius_lift_pair_eq] at three
  have constraint_indicator_product := pairing_box_add_of_opposite hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, matrix_family_pairing_comm hP (zeta ζ _), matrix_family_pairing_comm hP (_ ⊞₂ _)] at constraint_indicator_product
  rw [dist_sq_eq_symm_integral, adjoint_norm_sq_eq_five_mul h hE]
  linarith

section h_arg_14535
variable (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)))

private def prime_exponent_triple (q l₁ l₂ : ℕ) : Fin 3 → characteristic_locus → ℕ := ![stable_under_fiber_extension q l₁, fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω, stable_under_fiber_extension q l₂]
private theorem fiber_extension_sum (v : Fin 3) : PrimeLocalAnalysis.observable_relation (prime_exponent_triple q l₁ l₂ v) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [prime_exponent_triple, e₁, e₂]
private def shift (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : characteristic_locus) : ZMod (p ^ n) :=
  E α ω + ![(stable_under_fiber_extension q l₁ ω : ZMod (p ^ n)), stable_under_fiber_extension q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem dist_shifted_pair_le (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (z v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω := hi.2.1.smooth_curve_pair_function (fiber_extension_sum 1)
  have carry : dist (PrimeLocalAnalysis.witt_lift_matrix_condition W fun ω => stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) (PrimeLocalAnalysis.witt_lift_matrix_condition W fun ω => (stable_under_fiber_extension q l₁ ω + stable_under_fiber_extension q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((PrimeLocalAnalysis.distance_sq_eq_height_sub loc fun _ _ e => congrArg (· % q) e).trans_le (entropy_sub_mod_le_log_two loc ?_))
    intro ω
    linarith [fiber_digit_lt_base hq l₁ ω, fiber_digit_lt_base hq l₂ ω]
  have one := dist_translate_scaled_sum (z 1) (scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ 1)) (z 1) (image_kernel_factorizations W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show image_kernel_factorizations W l q l₁ l₂ 0 = scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ 0) from rfl,
    show image_kernel_factorizations W l q l₁ l₂ 2 = scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((MetricCone.dist_smul_smul l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem smul_shifted_lift {g : configuration_permutation_subgroup} (hg : ∀ α, prime_power_lift_condition_reindex g (E α) = shift E q l₁ l₂ α)
    (hW : prime_power_lift_condition_reindex g (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) = PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) (v : Fin 3) :
    g • (homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) = homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_pair_of_ne.1 hE)
  have u : ∀ v, siegel_uniformization_1 (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_add_left (uniformization_pair_of_ne.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (prime_exponent_triple q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (fiber_extension_sum v)
  have move : prime_power_lift_condition_reindex g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + prime_exponent_triple q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [prime_exponent_triple, h₀, h₁, add_add_add_comm]
  rw [PrimeLocalAnalysis.smul_box_add, (bounded_observable_scaled_pair_sum l ind.2.1).2.mono (fiber_extension_sum v) g hW]
  exact (congrArg (· ⊞₂ _) ((smul_zeta_eq_reindex h (u v) g).trans (congrArg _ move))).trans (zeta_add_observable_cancel h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem finite_box_estimate : (siegel_uniformization_1 fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) :=
  hi.finite_polynomial_system_estimate hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem dist_shifted_measure_le {δ : ℝ}
    (hδ : dist (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ δ) :
    dist (ad_sq_sub_two_i_smul_ad_eq_zero ζ (shift E q l₁ l₂) ⊞₂ local_measure_element W l q l₁ l₂) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := PrimeLocalAnalysis.exists_reindex_of_indep hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, prime_power_lift_condition_reindex g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ scaled_pair_sum W l (prime_exponent_triple q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, smul_perfect_field_interpolant p W g integral_block_form_injective]
    simp only [smul_shifted_lift h hE hi hg' hW]
  have move : g • (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) = ad_sq_sub_two_i_smul_ad_eq_zero ζ (shift E q l₁ l₂) ⊞₂ local_measure_element W l q l₁ l₂ := by
    rw [PrimeLocalAnalysis.smul_box_add, local_measure_element, (bounded_observable_scaled_pair_sum _ hi.2.1).2 g hW, adjoint_expression_eq_eval, h.modular_action_equivariance E _ g hE, funext hg', adjoint_expression_eq_eval]
  have mab_100 : dist h₀ (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((interpolate_dist_and_size_le W.mass p integral_block_form_injective _ _ _).1.trans (dist_shifted_pair_le hq hi _)) hδ)
  have valuation_aeval_lt_one_iff_specialize : dist h₀ (g • (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)) = dist h₀ (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) h₀]

include h hE hi in
private theorem inner_zeta_shift : MetricCone.matrix_family_bilinear_form (zeta ζ (E 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) = 2 * (n * κ) := by
  have := orthogonal_pairing_add h hE hi (zero_observable_bounded _) (bounded_observable_scaled_pair_sum (3 / 2 * l) hi.2.1) (independence_bounds_of_model_lifting_jump n (Pi.single 0 1)) (independence_bounds_of_model_lifting_jump n ![2, 1])
  rw [box_zero_eq_top, pairing_jump_eq_weighted_sum h hE, zeta_single h hE] at this
  simpa using! this

include h hE in
private theorem inner_zeta_add {Δ : Type} {A : characteristic_locus → ZMod (p ^ n)} {Z : characteristic_locus → Δ} (hA : siegel_uniformization_1 A) (h_le_1240 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 A Z)) (c : ℝ≥0) :
    MetricCone.matrix_family_bilinear_form (zeta ζ fun ω => A ω + E 0 ω) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W c (PrimeLocalAnalysis.exi_114 A Z)) ≤ c * (n * κ₁) := by
  have u₀ : siegel_uniformization_1 (E 0) := (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_pair_of_ne.1 hE)).1
  have u : siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 A (E 0)) := PrimeLocalAnalysis.uniform_pair_iff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have transformed_component : PrimeLocalAnalysis.bounded_observable W (PrimeLocalAnalysis.exi_114 A Z) (zeta ζ A) := zeta_bounded_observable h hA fun _ _ e => congrArg Prod.fst e
  have fL : PrimeLocalAnalysis.bounded_observable W (PrimeLocalAnalysis.exi_114 A Z) (scaled_pair_sum W c (PrimeLocalAnalysis.exi_114 A Z)) := bounded_observable_scaled_pair_sum c hi.2.1
  have exists_eval_growth_lipschitz := dist_translate_scaled_sum (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W c (PrimeLocalAnalysis.exi_114 A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, zeta_add_absorption h u, binary_sum_comm (zeta ζ A), ← zeta_single h hE, adjoint_expression_eq_eval, translate_add_translate h hE hi fL] at exists_eval_growth_lipschitz
  have sq := pow_le_pow_left₀ dist_nonneg exists_eval_growth_lipschitz 2
  rw [h.prod E _ _ _ _ _ hE hi transformed_component fL, h.add E _ _ hE, binary_sum_comm (ζ E _), dist_add_right_1, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral,
    zeta_scaled_pairing h hA h_le_1240, norm_sq_eq_gram_sum h hA, norm_sq_eq_gram_sum h (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_add_left u)).1,
    ← pairing_self_eq_norm_sq (_ ⊞₂ _), orthogonal_pairing_add h hE hi fL fL, pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at sq
  rw [adjoint_expression_eq_eval]
  linarith

include h hE hq hi in
private theorem local_measure_entropy_bound (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    MetricCone.matrix_family_bilinear_form (zeta ζ (shift E q l₁ l₂ 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have prime_algebra_of_polynomial_rows : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, h_loc_4191, hA, h_le_1240, hY, mab_100⟩ := exists_local_uniform_crt (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace mab_100 := mab_100.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have exists_uniform_approximation_exponent : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((entropy_error_le_one h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : PrimeLocalAnalysis.observable_relation (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂))
      (PrimeLocalAnalysis.exi_114 (fun ω => (Y ω : ZMod (p ^ n))) (PrimeLocalAnalysis.exi_114 (fun ω => Y ω / p ^ n) (stable_under_fiber_extension q l₂))) := fun ω ω' e => by
    simp only [PrimeLocalAnalysis.exi_114, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have bounded_polynomial_family_univ : PrimeLocalAnalysis.observable_relation (PrimeLocalAnalysis.exi_114 (fun ω => (Y ω : ZMod (p ^ n))) (PrimeLocalAnalysis.exi_114 (fun ω => Y ω / p ^ n) (stable_under_fiber_extension q l₂)))
      (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)) := fun ω ω' e => by
    simp only [PrimeLocalAnalysis.exi_114, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := inner_zeta_add h hE hA h_le_1240 (hY.mono (fun _ _ e => e) bounded_polynomial_family_univ) (3 / 2 * l)
  rw [show scaled_pair_sum W _ _ = scaled_pair_sum W _ (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)) from congrArg (_ • ·) (PrimeLocalAnalysis.valuation_matrix_eq_of_same_fibers bounded_polynomial_family_univ back)] at exact
  have mem_of_differential_valuation : siegel_uniformization_1 (shift E q l₁ l₂ 0) := (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_pair_of_ne.1 (finite_box_estimate hE hi).1)).1
  have h_loc_8478 : siegel_uniformization_1 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_add_left (PrimeLocalAnalysis.uniform_pair_iff.2
    ⟨hA, (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_pair_of_ne.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (bounded_polynomial_family_univ _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have has_deriv_at_linear_exp_action : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (dist_zeta_le h mem_of_differential_valuation h_loc_8478).trans (mul_le_mul_of_nonneg_left (exists_uniform_approximation_exponent
      (PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log ((mem_of_differential_valuation.1.exi_114 h_loc_8478.1).comp fun x => x.1 - x.2) 0) (frame_weight_nonneg _)
      ((event_functional_mono fun ω hω e => hω ?_).trans mab_100) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have integral_coordinate_specialization : ∀ {Z : characteristic_locus → ℕ}, (∀ ω, Z ω < q) → (Set.range (PrimeLocalAnalysis.exi_114 Z (stable_under_fiber_extension q l₂))).ncard ≤ q ^ 2 := fun int_109 => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [int_109 ω, fiber_digit_lt_base hq]
  have log_sq_le_rpow : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have transfer_definable_iff_from_distinguished_model : dist (local_measure_element W l q l₁ l₂) (scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂))) ≤ 3 * l * η := by
    have h₁ := exists_uniform_approximation_exponent (PrimeLocalAnalysis.disagreement_log_bound hi.2.1 hY.2.1 (integral_coordinate_specialization (fiber_digit_lt_base hq l₁))) (frame_weight_nonneg _)
      ((event_functional_mono fun ω hω e => hω (Prod.ext e rfl)).trans mab_100) (Real.log_natCast_nonneg _) log_sq_le_rpow
    have h₂ := exists_uniform_approximation_exponent (PrimeLocalAnalysis.disagreement_log_bound hY.2.1 hi.2.1 (integral_coordinate_specialization h_loc_4191)) (frame_weight_nonneg _)
      ((event_functional_mono fun ω hω e => hω (Prod.ext e.symm rfl)).trans mab_100) (Real.log_natCast_nonneg _) log_sq_le_rpow
    have swap := PrimeLocalAnalysis.entropy_le_of_observable (hY.2.1.exi_114 hi.2.1) (Z' := PrimeLocalAnalysis.exi_114 (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)) (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (trace_height_sqrt_bound W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have valuation_eq_uniformizer_pow_2 : MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have h_le_6674 : 0 ≤ n * κ := norm_sq_eq_gram_sum h mem_of_differential_valuation ▸ sq_nonneg _
    have h₁ : MetricCone.isi_100 (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [adjoint_norm_sq_eq_five_mul h hE, mul_pow, Real.sq_sqrt h_le_6674]; linarith) (by positivity) |>.2
    have h₂ : MetricCone.isi_100 (local_measure_element W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(image_kernel_norm_sq_bound W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt prime_algebra_of_polynomial_rows]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) prime_algebra_of_polynomial_rows]) (by positivity) |>.2
    have h₃ := dist_translate_scaled_sum (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) (local_measure_element W l q l₁ l₂) 0 0
    rw [box_zero_eq_top] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := pairing_sub_le_dist_mul_norm (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := pairing_sub_le_dist_mul_norm (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
    (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)))
  have dp := dist_translate_scaled_sum (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) (local_measure_element W l q l₁ l₂) (ad_sq_sub_two_i_smul_ad_eq_zero ζ E) (scaled_pair_sum W (3 / 2 * l) (PrimeLocalAnalysis.exi_114 Y (stable_under_fiber_extension q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matrix_family_pairing_comm (_ ⊞₂ _), matrix_family_pairing_comm (_ ⊞₂ _)] at c₁
  rw [zeta_norm_eq_sqrt h h_loc_8478] at c₂
  replace c₁ := c₁.trans (mul_le_mul valuation_eq_uniformizer_pow_2 has_deriv_at_linear_exp_action dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans transfer_definable_iff_from_distinguished_model) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end h_arg_14535

theorem trace_bound_of_fiber_stability (h : IndependentSumAdditivity ζ κ κ₁ l) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (PrimeLocalAnalysis.exi_114 (stable_under_fiber_extension q l₁) (stable_under_fiber_extension q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (perfect_field_interpolant p (integral_block_form _) (fun v => homogeneous_frobenius_lift ζ E v ⊞₂ image_kernel_factorizations W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hle_121, hi'⟩ := finite_box_estimate hE hi
  have exists_eval_growth_lipschitz := pairing_sub_le_dist_mul_norm (zeta ζ (shift E q l₁ l₂ 0)) (ad_sq_sub_two_i_smul_ad_eq_zero ζ (shift E q l₁ l₂) ⊞₂ local_measure_element W l q l₁ l₂)
    (ad_sq_sub_two_i_smul_ad_eq_zero ζ E ⊞₂ local_measure_element W l q l₁ l₂)
  rw [inner_zeta_shift h hle_121 hi', zeta_norm_eq_sqrt h (PrimeLocalAnalysis.uniform_pair_iff.1 (uniformization_pair_of_ne.1 hle_121)).1] at exists_eval_growth_lipschitz
  linarith [local_measure_entropy_bound h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (dist_shifted_measure_le h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end Ari_102.number_field_zeta_condition
