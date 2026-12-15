module
public import P.MemOfIterateSmulRelation_M78015
public import P.CardCharacterLinesLeFour_M87597
public import P.FactorialMemPrimeOfLogNormBound_M32656
public import P.SummableExponentialDeterminant_M98194
public import P.GeneratedFunctionAlgebraMulSl_M34109
public import P.ExistsIntegralSpecialLinearLift_M18020
import all P.ExistsModularBoundInBall_M14001
import all P.EventuallyDiscriminantNeAtInfty_M97143

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p} {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p} {R : PairedCoordinateIndices p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {W : Sub p} {i y : ℕ} {τ w : ℍ}

theorem matrix_orbit_count_le (X : residue_ring_mod_nat p) {K : ℝ} (h : #{A | A ∈ W ∧ A.det = X.det} ≤ K) :
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 ∈ W} : ℝ) ≤
      Fintype.card SL(2, ZMod p) ^ 2 * (2 * K / p ^ 3 + if X = 0 then 1 else 0) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have K0 := (Nat.cast_nonneg _).trans h
  split_ifs with e
  · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_of_eq_of_le (by rw [Fintype.card_prod, Nat.cast_mul, sq]) (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  refine le_trans ?_ ((sum_le_card_nsmul {A | A ∈ W ∧ A.det = X.det} (fun A => (#{z : SL(2, ZMod p) × SL(2, ZMod p) |
    z.1.1 * X * (z.2⁻¹).1 = A} : ℝ)) _ fun A _ => (le_div_iff₀ (by positivity)).2 (exi_113 e A).2).trans
    ((nsmul_eq_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun z a => ?_) card_biUnion_le
  exact mem_biUnion.2 ⟨z.1.1 * X * (z.2⁻¹).1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by
    rw [det_mul, det_mul, z.1.2, (z.2⁻¹).2, one_mul, mul_one]⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem iterate_relation_right_translation (g u : SL(2, ZMod p)) : u.1 * mem_of_iterate_smul_relation ψ (g * u, 1) = mem_of_iterate_smul_relation ψ (g, 1) := by
  rw [mem_of_iterate_smul_relation, mem_of_iterate_smul_relation, PairedCoordinateIndices.paired_mul_assoc, PairedCoordinateIndices.residue_action_assoc, ← Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

variable (H : modular_expansion_condition_1 (i, y) N₀ m₀ c F) (mixed_anticommutator_eq_scaled_delta : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.GeneratedFunctionAlgebra (i, y))
include H mixed_anticommutator_eq_scaled_delta hy hψ

omit H in
theorem sqrt_between_one_and_prime : 1 ≤ √y ∧ √y ≤ p := ⟨le_sqrt_of_sq_le (by exact_mod_cast mixed_anticommutator_eq_scaled_delta), sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
  exact_mod_cast hy.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by rcases hψ.2 with a | a <;> have := a.1 <;> omega))⟩⟩

theorem modular_exponential_sum_bound {k : ℕ} (hk : 1 ≤ k) {x : ℕ × ℕ × ℕ} (hx : x ∈ triple_indices k) :
    ((24 * paired_coordinate_degree c (mem_of_iterate_smul_relation ψ) !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℝ) ≤ 48 * N₀ * Fintype.card SL(2, ZMod p) ^ 2 *
      (4 / p ^ (4 - i) * exp (-(k : ℝ) / √y) + 4 * y / p ^ 4 * exp (-(k : ℝ) / (p * (p / √y))) + 2 * y / p ^ 3 *
        (if p ∣ k then exp (-(k : ℝ) / (p * (p / √y))) else 0) +
        2 * if p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 then exp (-(k : ℝ) / p ^ 2) else 0) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  obtain ⟨s1, s2⟩ := sqrt_between_one_and_prime mixed_anticommutator_eq_scaled_delta hy hψ
  have z : dist_le_of_rare_residue_error p (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = 0 ↔ p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, ZMod.natCast_eq_zero_iff]; tauto
  have d : (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate.det = k := by simp [← (mem_filter.1 hx).2.1, mul_comm]
  simp only [paired_coordinate_degree, ← z]
  generalize (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = X at d
  have r := fun z => coefficient_product_le_weight H ((relation_closure_subset hψ).1 z) (X := X) (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ => (r z).1))]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (r z).2) (by norm_num)).trans ?_
  simp only [mem_of_iterate_smul_relation, weight_matrix_action, ← mul_sum, sum_over_compatible_places (U := ψ), d, Int.cast_natCast]
  have c1 := matrix_orbit_count_le (dist_le_of_rare_residue_error p X) ((le_div_iff₀ (by positivity)).2 (card_det_fiber_le _ (.inr (inv_mem_of_residue_ne_zero hψ).1)))
  have c2 := matrix_orbit_count_le (W := int_102 ψ) (dist_le_of_rare_residue_error p X) (K := p ^ (4 - i) * (2 / p + if p ∣ k then 1 else 0)) (by
    rw [← show finrank (ZMod p) (int_102 ψ) = 4 - i by rw [finrank_intertwining_complement ψ, hψ.1]]
    split_ifs with e
    · exact (card_det_fiber_le_1 _ _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    · exact ((le_div_iff₀ (by positivity)).2 (card_det_fiber_le _ (.inl (by
        rwa [PrimeValuations.H.det_approx_eq, d, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])))).trans_eq (by ring))
  rw [hψ.1] at c1
  have com_109 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e1 : exp (-(2 * π / √y * k)) ≤ exp (-(k : ℝ) / √y) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have e2 : exp (-(2 * π * √y / p ^ 2 * k)) ≤ exp (-(k : ℝ) / (p * (p / √y))) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have spe_100 : exp (-(k : ℝ) / √y) ≤ exp (-(k : ℝ) / p ^ 2) := exp_le_exp.2 (by field_simp; nlinarith)
  have finite_prime_condition_of_max_valuation_diff : y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y))) ≤ exp (-(k : ℝ) / p ^ 2) := (mul_le_of_le_one_left (exp_pos _).le
    (div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity))).trans (exp_le_exp.2 (by field_simp; linarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul e1 c1 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul e2 c2 (by positivity) (by positivity)) (by positivity))) (by positivity))
    (by norm_num)).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add_right (show (if dist_le_of_rare_residue_error p X = 0 then 1 else 0) *
      (exp (-(k : ℝ) / √y) + y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y)))) ≤ _ by split_ifs <;> linarith) _) (by positivity)))
  generalize exp (-(k : ℝ) / √y) = u
  generalize exp (-(k : ℝ) / (p * (p / √y))) = v
  rcases (hψ.2.imp And.left And.left : i = 3 ∨ i = 2) with rfl | rfl <;> split_ifs <;> field_simp <;> ring

theorem nonarchimedean_prod_bound (hp : 37 ≤ p) (h : PrimeKernelExpansionData c m₀ N₀ (i, y) A r b β n m R) (hτ : wit_100 τ) (hw : wit_100 w) :
    log⁺ ‖∏ z, R (mem_of_iterate_smul_relation ψ z) τ w‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (10 ^ 10 * N₀ * log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨s1, s2⟩ := sqrt_between_one_and_prime mixed_anticommutator_eq_scaled_delta hy hψ
  have O := relation_closure_subset hψ
  choose L₀ l₀ h_mem_1062 using fun z => exists_bounded_cusp_unit 0 c N₀ (mem_of_iterate_smul_relation ψ z)
  choose L₁ l₁ hu₁ using fun z => exists_bounded_meromorphic_cusp_unit H hy (O.1 z)
  have q : ∀ {L : SL(2, ZMod p) × SL(2, ZMod p) → ℂ} {e : ℕ}, (∀ z, ‖L z‖ ≤ p ^ e) →
      log⁺ ‖∏ z, L z‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (e * log p) := fun a => by
    rw [norm_prod]
    exact (posLog_prod _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (a z)).trans_eq
      (by simp [posLog_pow, log_of_nat_eq_posLog, sq]))
  rw [h.prod_eq combined_arithmetic_conditions.1 H O h_mem_1062 hu₁ fun _ => H.modular_expansion_transform, norm_mul, norm_mul, norm_prod (Icc 1 m₀)]
  refine (posLog_mul.trans (add_le_add (posLog_mul.trans (add_le_add (q l₀) (q l₁))) ((posLog_prod _ _).trans (sum_le_sum fun k hk =>
    (congrArg _ (norm_prod _ _)).trans_le ((posLog_prod _ _).trans (sum_le_sum fun x hx => ((congrArg _ (norm_pow _ _)).trans
    (posLog_pow _ _)).trans_le (mul_le_mul_of_nonneg_right (modular_exponential_sum_bound H mixed_anticommutator_eq_scaled_delta hy hψ (mem_Icc.1 hk).1 hx) (exists_factorial_clear_denominator x)))))))).trans ?_
  have evr_100 : 1 ≤ p / √y := (one_le_div (by positivity)).2 s2
  have blm_100 : p / √y ≤ p := div_le_self (by positivity) s1
  have eta_100 : ∀ b : ℝ, 1 ≤ b → b ≤ p * p → 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) ≤ b ^ 2 * (6 * 10 ^ 6 * log p) := fun b u v => by
    have := log_le_log (by positivity) (show 2 * b ≤ p ^ 3 by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg b)]
  have frame_residual : (0 : ℝ) < y := Nat.cast_pos.2 mixed_anticommutator_eq_scaled_delta
  have t1 := mul_le_mul_of_nonneg_left ((prime_log_norm_bound hτ hw s1 m₀).trans ((eta_100 _ s1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right
    ((sq_sqrt frame_residual.le).trans_le (show (y : ℝ) ≤ p ^ (4 - i) by exact_mod_cast hy)) (by positivity)))) (show 0 ≤ 4 / (p : ℝ) ^ (4 - i) by positivity)
  have t2 := mul_le_mul_of_nonneg_left ((prime_log_norm_bound hτ hw (b := p * (p / √y)) (by nlinarith) m₀).trans (eta_100 _ (by nlinarith) (by gcongr)))
    (show 0 ≤ 4 * y / (p : ℝ) ^ 4 by positivity)
  have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_left ((projected_roots_condition hτ hw hL evr_100 m₀).trans (mul_le_mul_of_nonneg_left (eta_100 _ evr_100 (by nlinarith))
    (by positivity))) (show 0 ≤ 2 * y / (p : ℝ) ^ 3 by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (t1.trans_eq (c := 24 * 10 ^ 6 * log p) (by field_simp; ring))
    (t2.trans_eq (c := 24 * 10 ^ 6 * log p) (by rw [mul_pow, div_pow, sq_sqrt frame_residual.le]; field_simp; ring)))
    (matrix_submodule_bound_combined.trans_eq (c := 72 * 10 ^ 6 * log p ^ 2) (by rw [div_pow, sq_sqrt frame_residual.le]; field_simp; ring)))
    (mul_le_mul_of_nonneg_left (weighted_sum_dvd_triples_le (p := p) hτ hw m₀) two_pos.le))
    (show 0 ≤ 48 * N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 by positivity)
  refine (add_le_add_right (le_of_eq_of_le ?_ t) _).trans ?_
  · simp only [mul_sum (Icc 1 m₀), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp only [mul_zero, add_zero, sum_filter, mul_sum, ← sum_add_distrib] <;>
      exact sum_congr rfl fun x _ => by unfold factorial_mem_prime_of_log_norm_bound; split_ifs <;> ring
  · have g : (0 : ℝ) ≤ N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL three_ne_zero) g, mul_le_mul_of_nonneg_left hL g,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)) g]

omit H mixed_anticommutator_eq_scaled_delta hy in
theorem derivation_coordinate_valuation (h : PrimeKernelExpansionData c m₀ N₀ (i, y) A r b β n m R) (τ : ℍ) :
    (IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * N₀)) ∧
      IsBoundedAtImInfty fun z => R ψ z τ * ModularForm.discriminant z ^ (10 ^ 8 * N₀) := by
  have k := fun j => has_fourier_expansion_2.bounded_at_cusp_mul_discriminant (a := 10 ^ 8 * N₀) (h.expansion j) (h.pole.trans_eq (by ring))
  simp only [h.kernel_eq_double_basis_sum hψ, sum_mul]
  exact ⟨IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j') _).congr_left fun z => (mul_assoc _ _ _).symm,
    IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j) ((n : ℂ)⁻¹ * m ψ j j' * b j' τ)).congr_left fun z => by ring⟩

theorem size (hp : 37 ≤ p) (h : PrimeKernelExpansionData c m₀ N₀ (i, y) A r b β n m R) (τ₁ τ₂ : ℍ) :
    log ‖R ψ τ₁ τ₂‖ ≤ 10 ^ 30 * N₀ * (log⁺ ‖modular_discriminant τ₁‖ + log⁺ ‖modular_discriminant τ₂‖ + log p ^ 3) := by
  have O := (relation_closure_subset hψ).1
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  obtain ⟨w, hw, h1⟩ := modular_family_discriminant_bound hp (fun g => R (mem_of_iterate_smul_relation ψ (g, 1)) τ₁) _ (fun g => ⟨(modular_family_mdiff h (O _) τ₁).2.mul (hΔ.pow _),
    (derivation_coordinate_valuation (O _) h τ₁).1⟩) fun g γ z => by
      have := (h.modular_action_equivariance _ 1 γ τ₁ z (O (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ, 1))).1
      rwa [show γ.1.map ((↑) : ℤ → ZMod p) * mem_of_iterate_smul_relation ψ _ = _ from iterate_relation_right_translation g (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)] at this
  obtain ⟨v, wed_100, h2⟩ := modular_family_discriminant_bound hp (fun k z => ∏ g, R (mem_of_iterate_smul_relation ψ (g, k)) z w) (10 ^ 8 * N₀ * Fintype.card SL(2, ZMod p))
    (fun k => ⟨(manifold_differentiable_prod fun g _ => (modular_family_mdiff h (O _) w).1).mul (hΔ.pow _),
      (IsBigO.finsetProd (s := univ) fun g _ => (derivation_coordinate_valuation (O (g, k)) h w).2).congr (fun z => by
        rw [prod_mul_distrib, prod_const, ← pow_mul, card_univ]) (by simp)⟩)
    fun k γ z => prod_congr rfl fun g _ => (h.modular_action_equivariance _ γ 1 z w (O _)).2.trans (congrArg (R · z w) (PairedCoordinateIndices.paired_action_assoc _ _ _))
  have h3 := nonarchimedean_prod_bound H mixed_anticommutator_eq_scaled_delta hy hψ hp h wed_100 hw
  rw [Fintype.prod_prod_type_right] at h3
  replace h1 := h1 τ₂
  replace h2 := h2 τ₁
  rw [show mem_of_iterate_smul_relation ψ (1, 1) = ψ by simp [mem_of_iterate_smul_relation]] at h1
  have period_function_space : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  push_cast at h1 h2
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  refine (le_max_right 0 _).trans (le_of_mul_le_mul_left (show G * G * log⁺ _ ≤ _ from ?_) (mul_pos period_function_space period_function_space))
  have g : (0 : ℝ) ≤ G * G * N₀ := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 period_function_space.le, mul_nonneg g (posLog_nonneg (x := ‖modular_discriminant τ₁‖)),
    mul_nonneg g (posLog_nonneg (x := ‖modular_discriminant τ₂‖)), mul_nonneg g (pow_nonneg (log_natCast_nonneg p) 3)]

omit H mixed_anticommutator_eq_scaled_delta hy hψ in
theorem dedekind_prime_condition_of_witt (hI : PrimeValuations.witt_discriminant_condition) : dedekind_prime_ideal_condition_2 := fun p _ i y hp mixed_anticommutator_eq_scaled_delta hy => by
  obtain ⟨N, m₀, c, F, h0, h1, h2⟩ := hI p i y hp mixed_anticommutator_eq_scaled_delta hy
  have H := modular_expansion_of_residue_fourier h0 h1 h2
  have ht : (i, y) ≠ 0 := fun e => absurd (Prod.mk.inj e).2 (by omega)
  have E := prime_residue_condition_5 p _ _ _ c F hp ht H
  obtain ⟨r, b, β, n, m, R, h⟩ := core_of_filtered_valuation_hypotheses p _ _ _ c F _ hp ht H (fun ψ a => Fin.forall_fin_two.2 ⟨residue_pair_coefficient_le (E ψ a).2 H mixed_anticommutator_eq_scaled_delta hy a,
    (E ψ a).1.trans_le (residue_pair_coefficient_le (E _ a.exists_spanning_families_of_power_bound).2 H mixed_anticommutator_eq_scaled_delta hy a.exists_spanning_families_of_power_bound)⟩) le_rfl
  exact ⟨N, _, r, b, β, n, m, R, h.toCore, fun U τ₁ τ₂ a => scaled_coefficient_sum_bound H a mixed_anticommutator_eq_scaled_delta hy τ₁ τ₂ _
    (h.coefficient_sum_local_factors prime_residue_condition_holds_17 H a τ₁ τ₂) (h.exists_prescribed_local_factors_bound H hy (fun _ => H.modular_expansion_transform) a τ₁ τ₂),
    fun U τ₁ τ₂ a => size H mixed_anticommutator_eq_scaled_delta hy a hp h τ₁ τ₂⟩

end PrimeValuations.E
