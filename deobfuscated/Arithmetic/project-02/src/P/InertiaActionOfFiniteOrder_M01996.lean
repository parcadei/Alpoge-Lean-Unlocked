import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace analytic_derivative_condition_holds_5

variable {X : Type} {g : ℕ}

theorem coordinate_norm_sq_le_sum (C : X → FixedPairDecomposition ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem differentiable_function_pow [TopologicalSpace X] {m : ℕ} (R : BoundaryClosedFlags X m) (hm : meromorphic_differential_condition)
    (hR : R.radial_contraction_condition) (f : X → ℂ) (hf : R.is_differentiable_function f) (k : ℕ) : R.is_differentiable_function fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem boundary_flag_coefficient_bound [TopologicalSpace X] {m : ℕ} (R : BoundaryClosedFlags X m) (hm : meromorphic_differential_condition)
    (hR : R.radial_contraction_condition) (C : X → FixedPairDecomposition ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.is_differentiable_function fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.SeparatedBasisData (pair_decomposition_weight C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => differentiable_function_pow R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [pair_decomposition_weight]; rw [coordinate_norm_sq_le_sum]⟩
  rw [← coordinate_norm_sq_le_sum]
  obtain ⟨p, hp, eva_108⟩ := hz x hx
  simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ eva_108)) 2⟩

theorem growth_sub_scaled {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : complex_pullback_growth_condition σ φ a)
    (hχ : complex_pullback_growth_condition σ χ b) : complex_pullback_growth_condition σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have shifted_commutator_sandwich_eq_zero : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := abs_le.mp shifted_commutator_sandwich_eq_zero
  obtain ⟨scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := abs_le.mp det_eq_weight_two_minor
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem substituted_monomial_bounds (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (map_polynomial_family_comp M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * map_polynomial_family_comp) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) := by
  have h_lt_729 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * map_polynomial_family_comp) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * map_polynomial_family_comp)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * map_polynomial_family_comp))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * map_polynomial_family_comp) * h_lt_729

theorem punctured_pair_coefficient_bound (σ : ℂ → X) (C : X → FixedPairDecomposition ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (map_polynomial_family_comp a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (combine_arithmetic_bounds : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * map_polynomial_family_comp) ≤ M)
    (ha : complex_pullback_growth_condition σ (pair_decomposition_weight C P W) a) : -((W : ℝ) * map_polynomial_family_comp) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have szp_100 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * map_polynomial_family_comp) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have h_loc_3471 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * map_polynomial_family_comp) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [szp_100, combine_arithmetic_bounds, hc0, eventually_mem_nhdsWithin] with s hs h_mem_2166 aev_102 hs0
    have h_ne_zero_1215 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have height_linear_forms_le : w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) := by
      simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) :=
            Finset.sum_le_sum fun p _ => substituted_monomial_bounds _ s h_ne_zero_1215 p.1.2 W (hP _ p.2) map_polynomial_family_comp _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg h_ne_zero_1215.le _)
    have hpos :
        0 < w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, eva_108⟩ := h_mem_2166
      simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ eva_108)) 2⟩
    have exh_100 := Real.log_le_log hpos height_linear_forms_le
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos h_ne_zero_1215 _).ne', Real.log_rpow h_ne_zero_1215] at exh_100
    have hc := (abs_le.mp aev_102).1
    simp only [pair_decomposition_weight] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * map_polynomial_family_comp < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have exi_115 := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * map_polynomial_family_comp)) - 1))
  obtain ⟨s, h1, h2⟩ := (h_loc_3471.and exi_115).exists
  have h3 : 2 * (a + W * map_polynomial_family_comp) * ((Real.log K + c0) / (2 * (a + W * map_polynomial_family_comp)) - 1) ≤
      2 * (a + W * map_polynomial_family_comp) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * map_polynomial_family_comp) * ((Real.log K + c0) / (2 * (a + W * map_polynomial_family_comp))) = Real.log K + c0 := by
    have eva_108 : a + W * map_polynomial_family_comp ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem eventually_mem_meromorphic_domain_at_zero {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ meromorphic_domain e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem fiberwise_block_estimate [TopologicalSpace X] (hL : EquivariantRadialContraction) (hE : ArithmeticProductHypotheses) (hX : analytic_coefficient_growth) {n W : ℕ}
    (U : BoundaryClosedFlags X (n + 1)) (C : X → FixedPairDecomposition ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.radial_contraction_and_connected) (hN : FiberwiseBlockConditions U C G ψ) (hW : boundary_pair_condition U C P W)
    (SubspaceDivisorData : BoundaryClosedFlags X 1) (h_le_1259 : SubspaceDivisorData.radial_contraction_condition) (hsub : SubspaceDivisorData.Ω ⊆ U.Ω)
    (hp : ∀ i, SubspaceDivisorData.is_differentiable_function fun y => U.p y i) :
    0 ≤ SubspaceDivisorData.residue_degree_eq_finrank_of_surjective (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - pair_decomposition_weight C P W) := by
  obtain ⟨h_loc_16116, hMod, -, h_loc_14658⟩ := (hE.differential_family_estimate_2 (n + 1) X U hU.1).2 1 X SubspaceDivisorData id h_le_1259 continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), SubspaceDivisorData.is_differentiable_function fun x => (C x).c j w := fun j w => hMod _ (hN.germ_control_of_bounded_norm j w)
  have hψ : SubspaceDivisorData.IsMeromorphicUnitAtCusp ψ := h_loc_14658 ψ hN.inertia_action_of_finite_order
  have h_loc_6076 : FiberwiseBlockConditions SubspaceDivisorData C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (h_loc_16116 σ hσ)⟩
  have hme_109 : SubspaceDivisorData.SeparatedBasisData (pair_decomposition_weight C P W) :=
    boundary_flag_coefficient_bound SubspaceDivisorData hL.germ_control_of_bounded_norm h_le_1259 C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : SubspaceDivisorData.IsMeromorphicUnitAtCusp ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - pair_decomposition_weight C P W) := by
    unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span hme_109)
  obtain ⟨k, h_arg_1312, e, σ, r, h_loc_5964⟩ := hL.level_seven_fiber_relations X SubspaceDivisorData h_le_1259
  obtain ⟨b, v, hsum, hbv⟩ := hX g X SubspaceDivisorData C G ψ k h_arg_1312 e σ r h_le_1259 h_loc_5964 h_loc_6076
  obtain ⟨-, -, -, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, -, -⟩ := hL.meromorphic_differential_condition_2 X SubspaceDivisorData k h_arg_1312 e σ r h_le_1259 h_loc_5964
  choose a ha using fun i => finite_prime_condition_of_max_valuation_diff (pair_decomposition_weight C P W) i (Submodule.subset_span hme_109)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have has_independent_restrictions : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := h_loc_5964.2.2.1 i
    refine punctured_pair_coefficient_bound (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [eventually_mem_meromorphic_domain_at_zero he h_loc_5964.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.germ_control_of_bounded_norm 1 X SubspaceDivisorData h_le_1259).2.2.2.2.2.2.2.2 _ hβ).1
  have exists_weighted_homogeneous_monic_relation := integral_polynomial_hypothesis_of_aux_conditions _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => growth_sub_scaled _ (hbv i).2.1 (ha i))
  rw [(hL.degree X SubspaceDivisorData h_le_1259).1 _ _ exists_weighted_homogeneous_monic_relation]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => has_independent_restrictions i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h_loc_11380 : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_ne_zero_699 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum h_ne_zero_699
  rw [e1, h_loc_11380]
  rw [e2] at h1
  nlinarith

theorem fiberwise_block_regularity [TopologicalSpace X] (hL : EquivariantRadialContraction) (hE : ArithmeticProductHypotheses) (hX : analytic_coefficient_growth) {n W : ℕ}
    (U : BoundaryClosedFlags X (n + 1)) (C : X → FixedPairDecomposition ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.radial_contraction_and_connected) (hN : FiberwiseBlockConditions U C G ψ) (hW : boundary_pair_condition U C P W)
    (V : BoundaryClosedFlags X (n + 1)) (J : X → ℂ) (hV : U.has_unit_multiplier V J) :
    0 ≤ V.flag_functional (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - pair_decomposition_weight C P W) := by
  unfold BoundaryClosedFlags.flag_functional
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in exists_finite_coordinates_of_rel_prime n,
      (V.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - pair_decomposition_weight C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, h_mem_2487, -⟩, h_arg_11933, -⟩ := hV
  have h_loc_17868 := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, h_ne_zero_1086, h_le_610, -, -, h_loc_4295, -⟩ := (hb'.and h_loc_17868).exists
  rw [← h_ne_zero_1086]
  have h_loc_6669 : ∀ i, U.is_differentiable_function fun x => U.p x i := fun i => by
    simpa using (hL.germ_control_of_bounded_norm (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine fiberwise_block_estimate hL hE hX U C G ψ P hU hN hW (V.exists_branched_fibers_and_pullback L) h_le_610 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [h_mem_2487] at hx'
    exact hx'.1
  · intro i
    exact h_loc_4295 _ (h_arg_11933 _ (h_loc_6669 i))

theorem inertia_action_of_finite_order [TopologicalSpace X] (hL : EquivariantRadialContraction) {n W : ℕ}
    (U : BoundaryClosedFlags X (n + 1)) (C : X → FixedPairDecomposition ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.radial_contraction_and_connected) (hN : FiberwiseBlockConditions U C G ψ) (hW : boundary_pair_condition U C P W) :
    U.IsMeromorphicUnitAtCusp ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - pair_decomposition_weight C P W) := by
  have hme_109 := boundary_flag_coefficient_bound U hL.germ_control_of_bounded_norm hU.1 C P W hN.germ_control_of_bounded_norm hW.2.2
  have hψ := hN.inertia_action_of_finite_order
  unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span hme_109)

end analytic_derivative_condition_holds_5

theorem analytic_derivative_condition_holds_5 : generator_analytic_derivative_hypothesis := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (analytic_derivative_condition_holds_5.inertia_action_of_finite_order hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => analytic_derivative_condition_holds_5.fiberwise_block_regularity hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
