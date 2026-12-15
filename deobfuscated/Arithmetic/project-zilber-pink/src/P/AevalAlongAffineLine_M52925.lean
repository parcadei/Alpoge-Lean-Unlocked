import Mathlib
import P.SmallRangeSequence_M45041
import P.HalfCharacteristicMemLevel_M09811

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z Filter Topology

noncomputable section

theorem lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem one_lt_real_rank_complex : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem is_preconnected_lattice_compl (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank one_lt_real_rank_complex).isPreconnected

theorem is_open_lattice_compl_1 (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem has_deriv_at_weierstrass_p_1 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((is_open_lattice_compl_1 L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem weierstrass_p_not_constant_1 (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have h_loc_11950 := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun h_le_1649 => hw ⟨h_le_1649, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at h_loc_11950
  revert h_loc_11950
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem has_deriv_at_weierstrass_p_prime_1 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := is_open_lattice_compl_1 L
  have h_diff_20 : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have hlo_102 : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (h_diff_20 u hu).pow 2
      have h2 := has_deriv_at_weierstrass_p_1 L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have h_loc_6867 : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (has_deriv_at_weierstrass_p_1 L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have log_height_linear_family : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra eva_108
    have exi_115 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(h_loc_6867 u hu).eventually_ne eva_108, hUo.mem_nhds hu] with x hx hxU
      have := hlo_102 x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (is_preconnected_lattice_compl L) hu exi_115
    apply weierstrass_p_not_constant_1 L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (is_preconnected_lattice_compl L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := h_diff_20 w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (log_height_linear_family w hw)
  rwa [e] at this

theorem eval_derivative_shifted_cubic (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (eventually_cubic_difference_relation L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [eventually_cubic_difference_relation, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem directional_derivative_coordinate {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : admissible_complex_quadruple Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.exists_bounded_degree_map (z + s • v) k)
      (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + t • v)) (Λ.exists_monic_division_degree_bound v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by simpa using ht i
    have combine_arithmetic_bounds : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((has_deriv_at_weierstrass_p_1 _ hi).comp t combine_arithmetic_bounds).sub_const   (exists_adjoin_generator_smul_sq l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = definable_exists_coordinates i := rfl
    rw [e, coordinate_weight_eq, show (fun s : ℂ => Λ.exists_bounded_degree_map (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.period_coordinate_eq_ratio i (z i + s * v i) from funext fun s => by rw [period_coordinate_cast_add]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, integer_constraint_entry, MvPolynomial.aeval_X, period_component_apply, PeriodPairCorrespondence.weierstrass_function_component, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by simpa using ht i
    have combine_arithmetic_bounds : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((has_deriv_at_weierstrass_p_prime_1 _ hi).comp t combine_arithmetic_bounds).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = integer_constraint_entry i := rfl
    rw [e, aeval_derivative_formula, show (fun s : ℂ => Λ.exists_bounded_degree_map (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.weierstrass_function_component i (z i + s * v i) from funext fun s => by rw [period_component_apply]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  definable_exists_coordinates, MvPolynomial.aeval_X, period_coordinate_cast_add,
      PeriodPairCorrespondence.period_coordinate_eq_ratio, PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, Polynomial.coe_aeval_eq_eval, eval_derivative_shifted_cubic, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem aeval_along_affine_line {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : admissible_complex_quadruple Λ (z + t • v))
    (b : GeneratedDegreeBound) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + s • v)) b)
      (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + t • v)) (Λ.exists_monic_division_degree_bound v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.exists_monic_division_degree_bound v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := directional_derivative_coordinate Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def period_line_value {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (b : GeneratedDegreeBound) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + s • v)) b

theorem is_open_admissible_line {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} := by
  have e : {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [admissible_complex_quadruple]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (is_open_lattice_compl_1 (Λ.eval_sum_elim_eq_algebra_map_mul i)).preimage (by fun_prop)

theorem preconnected_admissible_line {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (hz : admissible_complex_quadruple Λ z) :
    IsPreconnected {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} := by
  have hs : {s : ℂ | admissible_complex_quadruple Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ admissible_complex_quadruple Λ (z + s • v) := hs
    simp only [admissible_complex_quadruple, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases h_loc_18471 : v i = 0
    · exact absurd (by simpa [h_loc_18471] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self h_loc_18471, mul_one]
  have hc := (Set.countable_iUnion fun i => (lattice_countable (Λ.eval_sum_elim_eq_algebra_map_mul i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank one_lt_real_rank_complex).isPreconnected

theorem polynomial_line_evaluation {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (b : GeneratedDegreeBound) (s : ℂ)
    (hs : s ∈ {s : ℂ | admissible_complex_quadruple Λ (z + s • v)}) :
    HasDerivAt (period_line_value Λ z v b) (period_line_value Λ z v (Λ.exists_monic_division_degree_bound v b) s) s :=
  aeval_along_affine_line Λ z v s hs b

theorem analytic_iterated_directional_evaluation {l : ℂ} (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (b : GeneratedDegreeBound) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (period_line_value Λ z v b)) (period_line_value Λ z v ((Λ.exists_monic_division_degree_bound v)^[n] b))
      {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have exi_115 : iteratedDeriv n (period_line_value Λ z v b) =ᶠ[𝓝 s] period_line_value Λ z v ((Λ.exists_monic_division_degree_bound v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((is_open_admissible_line Λ z v).mem_nhds hs) ih
    rw [exi_115.deriv_eq]
    exact (polynomial_line_evaluation Λ z v _ s hs).deriv

theorem iterate_coordinates_mem_subfield {l : ℂ} (Λ : PeriodPairCorrespondence l) (p : Ideal GeneratedDegreeBound) (v : Fin 4 → ℂ) (wed_100 : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.exists_monic_division_degree_bound v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact wed_100 _ (ih b hb)

theorem infinite_coordinate_ratio_image {l : ℂ} (Λ : PeriodPairCorrespondence l) (i : Fin 4) :
    (Λ.period_coordinate_eq_ratio i '' ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.period_coordinate_eq_ratio i) ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((has_deriv_at_weierstrass_p_1 (Λ.eval_sum_elim_eq_algebra_map_mul i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (is_preconnected_lattice_compl (Λ.eval_sum_elim_eq_algebra_map_mul i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply weierstrass_p_not_constant_1 (Λ.eval_sum_elim_eq_algebra_map_mul i) (PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) ((Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁ / 2, (Λ.eval_sum_elim_eq_algebra_map_mul i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [PeriodPairCorrespondence.period_coordinate_eq_ratio] using h

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation residue_matrix_condition_6.WeierstrassPolynomials_1.Z Filter Topology

theorem weierstrass_polynomial_condition_7 : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_elimination_condition_61 := by
  intro l Λ z v t b ht
  exact aeval_along_affine_line Λ z v t ht b

theorem weierstrass_polynomial_specialization_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.small_range_polynomial_specialization_condition := by
  intro l Λ p z v hz wed_100 bounded_specialize_integer_variables
  refine ⟨bounded_specialize_integer_variables, fun b hb => ?_⟩
  have hUo := is_open_admissible_line Λ z v
  have hUc := preconnected_admissible_line Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} := by
    show admissible_complex_quadruple Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} := by
    show admissible_complex_quadruple Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact bounded_specialize_integer_variables
  have han : AnalyticOnNhd ℂ (period_line_value Λ z v b) {s : ℂ | admissible_complex_quadruple Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (polynomial_line_evaluation Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have exi_115 : period_line_value Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (period_line_value Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [analytic_iterated_directional_evaluation Λ z v b i h0]
      have := hz.2 _ (iterate_coordinates_mem_subfield Λ p v wed_100 i b hb)
      simpa [period_line_value] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 exi_115 h1
  simpa [period_line_value] using h

theorem weierstrass_degree_estimate_1 : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_level_condition_4 := by
  intro l Λ p F hF h_loc_15404 eva_108 htop
  obtain ⟨z0, h_loc_8439⟩ := eva_108
  have szp_100 : ∀ w : Fin 4 → ℂ, admissible_complex_quadruple Λ w → MvPolynomial.eval (fun i => Λ.period_coordinate_eq_ratio i (w i)) F = 0 := by
    intro w hw
    have wed_100 : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := weierstrass_polynomial_specialization_condition l Λ p z0 (w - z0) h_loc_8439 wed_100 (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ h_loc_15404
    rw [weierstrass_coordinate_hom, MvPolynomial.aeval_rename,
      show (Λ.exists_bounded_degree_map w ∘ Fin.castAdd 4) = fun i => Λ.period_coordinate_eq_ratio i (w i) from funext fun i => period_coordinate_cast_add Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (infinite_coordinate_ratio_image Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.period_coordinate_eq_ratio i (w i) from funext fun i => (hwx i).symm]
  exact szp_100 w hw

end residue_matrix_condition_6.WeierstrassPolynomials_1
