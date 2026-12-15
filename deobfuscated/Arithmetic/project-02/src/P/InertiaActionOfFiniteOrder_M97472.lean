import P.ContainsSpecialLinear_M35730

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100

open Set Filter Topology Metric
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)

namespace contains_special_linear

open Hyperbolic_1 (exists_bounded_radical_certificate)

variable {X ι : Type}

theorem coordinate_norm_sq_le_sum (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι) (x : X) :
    ∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)) =
      w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (i : Fin P.card) x =>
        c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1)) x := by
  simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  rw [← Finset.sum_coe_sort P]
  rw [Equiv.sum_comp P.equivFin.symm (fun p : P => ‖c p.1 x ^ (W / wt p.1)‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]

theorem differentiable_function_pow [TopologicalSpace X] {m : ℕ} (R : BoundaryClosedFlags X m) (hm : meromorphic_differential_condition)
    (hR : R.radial_contraction_condition) (f : X → ℂ) (hf : R.is_differentiable_function f) (k : ℕ) : R.is_differentiable_function fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem boundary_flag_coefficient_bound [TopologicalSpace X] {m : ℕ} (R : BoundaryClosedFlags X m) (hm : meromorphic_differential_condition)
    (hR : R.radial_contraction_condition) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.is_differentiable_function (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.SeparatedBasisData fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p))) := by
  refine ⟨P.card, fun i x => c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1),
    fun i => differentiable_function_pow R hm hR _ (hc _) _, fun x hx => ?_⟩
  rw [← coordinate_norm_sq_le_sum]
  refine ⟨?_, rfl⟩
  obtain ⟨p, hp, eva_108⟩ := hz x hx
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨p, hp, pow_pos (norm_pos_iff.mpr eva_108) _⟩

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
    ‖c‖ ^ (2 * (W / w)) ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) := by
  have h_lt_729 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * map_polynomial_family_comp) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * map_polynomial_family_comp)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c‖ ^ (2 * (W / w))
      ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * map_polynomial_family_comp))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * map_polynomial_family_comp) * h_lt_729

def size (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) : X → ℝ :=
  fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))

theorem punctured_pair_coefficient_bound (σ : ℂ → X) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) (map_polynomial_family_comp a : ℝ)
    (hP : ∀ p ∈ P, wt p ∣ W)
    (combine_arithmetic_bounds : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, c p (σ s) ≠ 0)
    (hb : ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * map_polynomial_family_comp) ≤ M)
    (ha : complex_pullback_growth_condition σ (size c wt P W) a) : -((W : ℝ) * map_polynomial_family_comp) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) with hK
  have szp_100 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p ∈ P,
      ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * map_polynomial_family_comp) ≤ M p :=
    (Filter.eventually_all_finset P).mpr fun p _ => hM p
  have h_loc_3471 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * map_polynomial_family_comp) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [szp_100, combine_arithmetic_bounds, hc0, eventually_mem_nhdsWithin] with s hs h_mem_2166 aev_102 hs0
    have h_ne_zero_1215 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have height_linear_forms_le : ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) := by
      calc ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p))
          ≤ ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) :=
            Finset.sum_le_sum fun p hp => substituted_monomial_bounds _ s h_ne_zero_1215 (wt p) W (hP p hp) map_polynomial_family_comp _ (hs p hp)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * map_polynomial_family_comp)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg h_ne_zero_1215.le _)
    have hpos : 0 < ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) := by
      obtain ⟨p, hp, eva_108⟩ := h_mem_2166
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨p, hp, pow_pos (norm_pos_iff.mpr eva_108) _⟩
    have exh_100 := Real.log_le_log hpos height_linear_forms_le
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos h_ne_zero_1215 _).ne', Real.log_rpow h_ne_zero_1215] at exh_100
    have hc := (abs_le.mp aev_102).1
    simp only [size] at hc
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

theorem separated_basis_of_nonvanishing [TopologicalSpace X] {m : ℕ} (R : BoundaryClosedFlags X m) (hm : meromorphic_differential_condition)
    (hR : R.radial_contraction_condition) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.is_differentiable_function (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.SeparatedBasisData (size c wt P W) :=
  boundary_flag_coefficient_bound R hm hR c wt W P hc hz

theorem fiberwise_block_estimate [TopologicalSpace X] (hL : EquivariantRadialContraction) (hE : ArithmeticProductHypotheses) {k W E : ℕ}
    (U : BoundaryClosedFlags X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.radial_contraction_and_connected) (hψ : U.IsMeromorphicUnitAtCusp ψ) (hc : ∀ p, U.is_differentiable_function (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : BoundaryClosedFlags X 1, C.radial_contraction_condition → (∀ f, U.is_differentiable_function f → C.is_differentiable_function f) →
      (∀ σ, C.matrix_orbit_condition σ → U.matrix_orbit_condition σ) → valuation_subring_derivation_family_condition C ψ c wt E)
    (SubspaceDivisorData : BoundaryClosedFlags X 1) (h_le_1259 : SubspaceDivisorData.radial_contraction_condition) (hsub : SubspaceDivisorData.Ω ⊆ U.Ω)
    (hp : ∀ i, SubspaceDivisorData.is_differentiable_function fun y => U.p y i) :
    0 ≤ SubspaceDivisorData.residue_degree_eq_finrank_of_surjective (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  obtain ⟨h_loc_16116, hMod, -, h_loc_14658⟩ := (hE.blocks.differential_family_estimate_2 (k + 1) X U hU.1).2 1 X SubspaceDivisorData id h_le_1259
    continuousOn_id (fun x hx => hsub hx) hp
  have nonvanishing_on_closed_ball_of_frequently : ∀ p, SubspaceDivisorData.is_differentiable_function (c p) := fun p => hMod _ (hc p)
  have h_loc_21136 : SubspaceDivisorData.IsMeromorphicUnitAtCusp ψ := h_loc_14658 ψ hψ
  have hme_109 : SubspaceDivisorData.SeparatedBasisData (size c wt P W) :=
    separated_basis_of_nonvanishing SubspaceDivisorData hL.germ_control_of_bounded_norm h_le_1259 c wt W P nonvanishing_on_closed_ball_of_frequently (fun x hx => hz x (hsub hx))
  have hβ : SubspaceDivisorData.IsMeromorphicUnitAtCusp ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
    unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at h_loc_21136 ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h_loc_21136) (Submodule.subset_span hme_109)
  obtain ⟨m, h_arg_1312, e, σ, r, h_loc_5964⟩ := hL.level_seven_fiber_relations X SubspaceDivisorData h_le_1259
  obtain ⟨b, v, hsum, hbv⟩ :=
    hC SubspaceDivisorData h_le_1259 (fun f hf => hMod f hf) (fun σ hσ => h_loc_16116 σ hσ) m h_arg_1312 e σ r h_loc_5964
  obtain ⟨-, -, -, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, -, -⟩ := hL.meromorphic_differential_condition_2 X SubspaceDivisorData m h_arg_1312 e σ r h_le_1259 h_loc_5964
  choose a ha using fun i => finite_prime_condition_of_max_valuation_diff (size c wt P W) i (Submodule.subset_span hme_109)
  have has_independent_restrictions : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := h_loc_5964.2.2.1 i
    refine punctured_pair_coefficient_bound (σ i) c wt P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [eventually_mem_meromorphic_domain_at_zero he h_loc_5964.1] with s hs
    exact hz _ (hsub (hmem s hs).1)
  have hcont := ((hL.germ_control_of_bounded_norm 1 X SubspaceDivisorData h_le_1259).2.2.2.2.2.2.2.2 _ hβ).1
  have exists_weighted_homogeneous_monic_relation := integral_polynomial_hypothesis_of_aux_conditions _ (fun i => (((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => growth_sub_scaled _ (hbv i).2.1 (ha i))
  rw [(hL.degree X SubspaceDivisorData h_le_1259).1 _ _ exists_weighted_homogeneous_monic_relation]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => has_independent_restrictions i
  have e1 : ∑ i, ((((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + E) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have h_loc_11380 : (((W * (1 + E) : ℕ) : ℝ)) = W * (1 + (E : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h_ne_zero_699 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum h_ne_zero_699
  rw [e1, h_loc_11380]
  rw [e2] at h1
  nlinarith

theorem fiberwise_block_regularity [TopologicalSpace X] (hL : EquivariantRadialContraction) (hE : ArithmeticProductHypotheses) {k W E : ℕ}
    (U : BoundaryClosedFlags X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.radial_contraction_and_connected) (hψ : U.IsMeromorphicUnitAtCusp ψ) (hc : ∀ p, U.is_differentiable_function (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : BoundaryClosedFlags X 1, C.radial_contraction_condition → (∀ f, U.is_differentiable_function f → C.is_differentiable_function f) →
      (∀ σ, C.matrix_orbit_condition σ → U.matrix_orbit_condition σ) → valuation_subring_derivation_family_condition C ψ c wt E)
    (V : BoundaryClosedFlags X (k + 1)) (J : X → ℂ) (hV : U.has_unit_multiplier V J) :
    0 ≤ V.flag_functional (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  unfold BoundaryClosedFlags.flag_functional
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in exists_finite_coordinates_of_rel_prime k,
      (V.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, h_mem_2487, -⟩, h_arg_11933, -⟩ := hV
  have h_loc_17868 := (hL.line k).2.2.2.2.2 X V hVs
  have := (hL.line k).1
  obtain ⟨L, h_ne_zero_1086, h_le_610, -, -, h_loc_4295, -⟩ := (hb'.and h_loc_17868).exists
  rw [← h_ne_zero_1086]
  have h_loc_6669 : ∀ i, U.is_differentiable_function fun x => U.p x i := fun i => by
    simpa using (hL.germ_control_of_bounded_norm (k + 1) X U hU.1).1 (MvPolynomial.X i)
  refine fiberwise_block_estimate hL hE U ψ c wt P hU hψ hc hP hz hC (V.exists_branched_fibers_and_pullback L) h_le_610 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [h_mem_2487] at hx'
    exact hx'.1
  · intro i
    exact h_loc_4295 _ (h_arg_11933 _ (h_loc_6669 i))

theorem inertia_action_of_finite_order [TopologicalSpace X] (hL : EquivariantRadialContraction) {k W E : ℕ}
    (U : BoundaryClosedFlags X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.radial_contraction_and_connected) (hψ : U.IsMeromorphicUnitAtCusp ψ) (hc : ∀ p, U.is_differentiable_function (c p))
    (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) :
    U.IsMeromorphicUnitAtCusp ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
  have hme_109 := separated_basis_of_nonvanishing U hL.germ_control_of_bounded_norm hU.1 c wt W P hc hz
  unfold BoundaryClosedFlags.IsMeromorphicUnitAtCusp at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span hme_109)

end contains_special_linear

theorem contains_special_linear : differential_integral_compatibility_1 := by
  intro hL hE k W E X ι _ U ψ c wt P hU hψ hc _ hP hz hC ε hε
  rw [← Nat.cast_smul_eq_nsmul ℝ (W * (1 + E)) ψ]
  exact hE.blocks.dual k X U _ hU (contains_special_linear.inertia_action_of_finite_order (E := E) hL U ψ c wt P hU hψ hc hz)
    (Or.inr fun V J hV =>
      contains_special_linear.fiberwise_block_regularity hL hE U ψ c wt P hU hψ hc hP hz hC V J hV) ε hε

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
