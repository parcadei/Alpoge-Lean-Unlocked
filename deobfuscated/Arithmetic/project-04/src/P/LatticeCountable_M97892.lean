import Mathlib
import P.ExistsMonicDivisionDegreeBound_M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.NumberFieldDerivative

open Filter Topology

noncomputable section

theorem lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.mp this

theorem is_preconnected_lattice_compl (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem has_deriv_at_weierstrass_p_2 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have h := (L.differentiableOn_weierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [PeriodPair.deriv_weierstrassP] using h.hasDerivAt

theorem has_deriv_at_weierstrass_p_prime_2 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L) (deriv (PeriodPair.derivWeierstrassP L) z) z :=
  ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem weierstrass_deriv_mul_residual (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z * (deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 := (has_deriv_at_weierstrass_p_prime_2 L hz).pow 2
  have hp := has_deriv_at_weierstrass_p_2 L hz
  have h2 := (((hp.pow 3).const_mul (4 : ℂ)).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hU] with w hw
    exact L.derivWeierstrassP_sq w hw
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat] at this
  linear_combination (1 / 2 : ℂ) * this

theorem weierstrass_second_deriv (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (PeriodPair.derivWeierstrassP L) z = 6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hUo : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have h_diff_20 : DifferentiableOn ℂ (deriv (PeriodPair.derivWeierstrassP L)) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).deriv).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun w => deriv (PeriodPair.derivWeierstrassP L) w -
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact h_diff_20.sub (((L.differentiableOn_weierstrassP.pow 2).const_mul 6).sub_const _)
  by_contra eva_108
  have hne' : deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.2 eva_108
  have exi_115 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
    filter_upwards [(han z hz).continuousAt.eventually_ne hne', hUo.mem_nhds hz] with w hw h_mem_1579
    exact (mul_eq_zero.1 (weierstrass_deriv_mul_residual L h_mem_1579)).resolve_right hw
  have house_zero_2 := (L.analyticOnNhd_derivWeierstrassP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (is_preconnected_lattice_compl L) hz exi_115
  have hc : ContinuousAt (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have ht : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have height_pair_one : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    have h_loc_12455 : w ≠ 0 := hw0
    have h_le_1649 : w ∉ L.lattice := by
      intro h; exact hw ⟨h, h_loc_12455⟩
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) w
    have h_loc_8439 := house_zero_2 h_le_1649
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero] at hd h_loc_8439
    rw [hd, h_loc_8439, zero_add]
    field_simp
  exact two_ne_zero (tendsto_nhds_unique height_pair_one ht)

theorem has_deriv_at_eval_curve {n : ℕ} (X : ℂ → Fin n → ℂ) (X' : Fin n → ℂ) (ζ : ℂ)
    (hX : ∀ j, HasDerivAt (fun w => X w j) (X' j) ζ) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (X w) P)
      (∑ j, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv j P) * X' j) ζ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const ζ a
  | add p q hp hq =>
    simpa [map_add, Finset.sum_add_distrib, add_mul] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.mul (hX j)
    have hs : ∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * X' i =
        (∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i p) * X' i) * X ζ j +
          MvPolynomial.eval (X ζ) p * X' j := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    rw [hs]
    simpa [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hX j)

section subspace_weight

variable {l : ℂ} (Λ : residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence l)

theorem weierstrass_shifted_quadratic (i : Fin 4) (x : ℂ) :
    Polynomial.eval x (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) =
      3 * (x + residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 3) ^ 2 - (Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4 := by
  simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp

theorem eval_aeval_eq_aeval_eval_2 (x : Fin 8 → ℂ) (a : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound) (q : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval a q) = Polynomial.eval (MvPolynomial.eval x a) q := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound →ₐ[ℂ] ℂ) a q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
  exact h.symm

theorem finset_sum_derivation_apply (s : Finset (Fin 4)) (D : Fin 4 → Derivation ℂ residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound)
    (P : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem eval_differential_expression (x : Fin 8 → ℂ) (v : Fin 4 → ℂ) (P : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound) :
    MvPolynomial.eval x (Λ.exists_monic_division_degree_bound v P) = ∑ i, v i * (2 * x (Fin.natAdd 4 i) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.castAdd 4 i) P) +
      Polynomial.eval (x (Fin.castAdd 4 i)) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.natAdd 4 i) P)) := by
  rw [residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.exists_monic_division_degree_bound, finset_sum_derivation_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.smul_apply, residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.generated_algebra_coordinate_derivation, Derivation.add_apply, smul_eq_mul]
  simp [MvPolynomial.smul_eval, eval_aeval_eq_aeval_eval_2, residue_matrix_condition_6.WeierstrassPolynomials_1.definable_exists_coordinates, residue_matrix_condition_6.WeierstrassPolynomials_1.integer_constraint_entry]
  ring

theorem has_deriv_at_polynomial_line (z v : Fin 4 → ℂ) (ζ : ℂ) (h : ∀ i, z i + ζ * v i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (P : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound) :
    HasDerivAt (fun w => MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + w * v i) P)
      (MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + ζ * v i) (Λ.exists_monic_division_degree_bound v P)) ζ := by
  have coefficient_linear_map_3 : ∀ i, HasDerivAt (fun w : ℂ => z i + w * v i) (v i) ζ := fun i => by
    simpa using ((hasDerivAt_id ζ).mul_const (v i)).const_add (z i)
  let X' : Fin 8 → ℂ := Fin.addCases (motive := fun _ => ℂ)
    (fun i => v i * PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (z i + ζ * v i))
    (fun i => v i * (3 * PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (z i + ζ * v i) ^ 2 - (Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4))
  have hX : ∀ j, HasDerivAt (fun w => Λ.exists_bounded_degree_map (fun i => z i + w * v i) j) (X' j) ζ := by
    intro j
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => HasDerivAt (fun w => Λ.exists_bounded_degree_map (fun i => z i + w * v i) j) (X' j) ζ)
      (fun i => ?_) (fun i => ?_) j
    · simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_left, residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.period_coordinate_eq_ratio, X']
      have := ((has_deriv_at_weierstrass_p_2 _ (h i)).comp ζ (coefficient_linear_map_3 i)).sub_const (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l / 3)
      simpa [Function.comp_def, mul_comm] using this
    · simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_right, residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.weierstrass_function_component, X']
      have := ((has_deriv_at_weierstrass_p_prime_2 _ (h i)).comp ζ (coefficient_linear_map_3 i)).div_const 2
      rw [weierstrass_second_deriv _ (h i)] at this
      exact this.congr_deriv (by ring)
  convert has_deriv_at_eval_curve _ X' ζ hX P using 1
  have hs : ∀ g : Fin 8 → ℂ, ∑ j, g j =
      ∑ i : Fin 4, g (Fin.castAdd 4 i) + ∑ i : Fin 4, g (Fin.natAdd 4 i) :=
    fun g => by exact Fin.sum_univ_add (a := 4) (b := 4) g
  rw [eval_differential_expression, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_left, Fin.addCases_right, X', residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.period_coordinate_eq_ratio,
    residue_matrix_condition_6.WeierstrassPolynomials_1.PeriodPairCorrespondence.weierstrass_function_component, weierstrass_shifted_quadratic]
  ring

def polynomial_differential_expression (z v : Fin 4 → ℂ) : Set ℂ := {w | ∀ i, z i + w * v i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice}

theorem is_open_differential_locus (z v : Fin 4 → ℂ) : IsOpen (polynomial_differential_expression Λ z v) := by
  have : polynomial_differential_expression Λ z v = ⋂ i, (fun w : ℂ => z i + w * v i) ⁻¹' ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice : Set ℂ)ᶜ := by
    ext w; simp [polynomial_differential_expression]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((Λ.eval_sum_elim_eq_algebra_map_mul i).isClosed_lattice.isOpen_compl).preimage (by fun_prop)

theorem eval_line_substitution (z v : Fin 4 → ℂ) (P : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound) (k : ℕ) : ∀ ζ ∈ polynomial_differential_expression Λ z v,
    iteratedDeriv k (fun w => MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + w * v i) P) ζ =
      MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + ζ * v i) ((⇑(Λ.exists_monic_division_degree_bound v))^[k] P) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    rw [iteratedDeriv_succ]
    have exi_115 : iteratedDeriv k (fun w => MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + w * v i) P)
        =ᶠ[𝓝 ζ] fun w => MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + w * v i) ((⇑(Λ.exists_monic_division_degree_bound v))^[k] P) := by
      filter_upwards [(is_open_differential_locus Λ z v).mem_nhds hζ] with w hw using ih w hw
    rw [exi_115.deriv_eq, (has_deriv_at_polynomial_line Λ z v ζ hζ _).deriv, Function.iterate_succ_apply']

theorem differentiable_polynomial_along_line_1 (z v : Fin 4 → ℂ) (P : residue_matrix_condition_6.WeierstrassPolynomials_1.GeneratedDegreeBound) :
    DifferentiableOn ℂ (fun w => MvPolynomial.eval (Λ.exists_bounded_degree_map fun i => z i + w * v i) P) (polynomial_differential_expression Λ z v) :=
  fun ζ hζ => (has_deriv_at_polynomial_line Λ z v ζ hζ P).differentiableAt.differentiableWithinAt

end subspace_weight

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.NumberFieldDerivative
