import Mathlib

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.Q
open Filter Topology Polynomial

variable {d : Type}

def LocalAutomorphismCompatibility (K : Subfield ℂ) (P : MvPolynomial d ℂ) : Prop := ∀ m, P.coeff m ∈ K
def polynomial_defined_over (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, LocalAutomorphismCompatibility K (P.coeff n)
def ev (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ := (P.map (MvPolynomial.eval w)).eval y
def analytic_germ_over [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ polynomial_defined_over K P ∧ ∀ᶠ w in 𝓝 a, ev P w (ψ w) = 0

variable {K : Subfield ℂ}
def up (d : Type) (K : Subfield ℂ) : MvPolynomial d K →+* MvPolynomial d ℂ := MvPolynomial.map K.subtype

theorem eq_of_lift_congruent : Function.Injective (up d K) := MvPolynomial.map_injective _ K.subtype.injective

theorem compatible_iff_mem_range {P : MvPolynomial d ℂ} : LocalAutomorphismCompatibility K P ↔ P ∈ Set.range (up d K) := by
  refine ⟨fun h => ⟨∑ m ∈ P.support, MvPolynomial.monomial m ⟨_, h m⟩, ?_⟩, ?_⟩
  · simp [up, MvPolynomial.map_monomial]
  · rintro ⟨P, rfl⟩ m
    rw [up, MvPolynomial.coeff_map]
    exact (P.coeff m).2

theorem defined_over_iff_map {P : Polynomial (MvPolynomial d ℂ)} : polynomial_defined_over K P ↔ ∃ P₀ : Polynomial (MvPolynomial d K), P₀.map (up d K) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact forall_congr' fun n => compatible_iff_mem_range

theorem eval_lift_eq (w : d → ℂ) (p : MvPolynomial d K) : MvPolynomial.eval w (up d K p) = MvPolynomial.aeval w p := by
  rw [up, MvPolynomial.eval_map]
  rfl

theorem exists_trace_span_element {R : Type} [CommRing R] [IsDomain R] [CharZero R] (P : R[X]) (hP : P ≠ 0) :
    ∃ (Q u v : R[X]) (h : R) (n : ℕ), h ≠ 0 ∧ Q ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C h := by
  let F := FractionRing R
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  haveI : CharZero F := charZero_of_injective_algebraMap inj
  have matrix_map_injective := Polynomial.map_injective _ inj
  have cl : ∀ p : F[X], ∃ (b : R) (q : R[X]), b ≠ 0 ∧ q.map (algebraMap R F) = C (algebraMap R F b) * p := fun p => by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    exact ⟨b, _, nonZeroDivisors.ne_zero hb, by rw [e, Algebra.smul_def]; rfl⟩
  obtain ⟨q, n, sq, -, s, hs⟩ := exists_squarefree_dvd_pow_of_ne_zero ((Polynomial.map_ne_zero_iff inj).2 hP)
  obtain ⟨x, y, hxy⟩ := (separable_def' q).1 (PerfectField.separable_iff_squarefree.2 sq)
  obtain ⟨b, Q, exi_122, hQ⟩ := cl q
  obtain ⟨c, S, c0, hS⟩ := cl s
  obtain ⟨e, X', e0, hX⟩ := cl x
  obtain ⟨f, Y', pair_eq_code_of_equality, hY⟩ := cl y
  refine ⟨C c * Q, C f * X', C e * Y', e * f * c * b, n + 1, by simp [*], mul_ne_zero (C_ne_zero.2 c0) fun k => ?_,
    n.succ_pos, ⟨S * Q * C (c ^ n * b ^ n), matrix_map_injective ?_⟩, matrix_map_injective ?_⟩
  · rw [k, Polynomial.map_zero] at hQ
    exact mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff _ inj).2 exi_122)) sq.ne_zero hQ.symm
  · simp only [Polynomial.map_pow, Polynomial.map_mul, map_C, hQ, hS, map_mul, map_pow]
    linear_combination (C (algebraMap R F c) ^ (n + 1) * C (algebraMap R F b) ^ (n + 1) * q) * hs
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hQ, hX, hY, map_mul, derivative_C_mul]
    linear_combination (C (algebraMap R F e) * C (algebraMap R F f) * C (algebraMap R F c) *
      C (algebraMap R F b)) * hxy

theorem exists_common_leading_coefficient_multiple {ι : Type} [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)) (hP : ∀ j, P j ≠ 0 ∧ polynomial_defined_over K (P j)) :
    ∃ (Q : ι → Polynomial (MvPolynomial d ℂ)) (h : MvPolynomial d ℂ), h ≠ 0 ∧ LocalAutomorphismCompatibility K h ∧ ∀ j, (Q j).leadingCoeff ∣ h ∧
      polynomial_defined_over K (Q j) ∧ (∃ n, 0 < n ∧ P j ∣ Q j ^ n) ∧
      ∃ u v, polynomial_defined_over K u ∧ polynomial_defined_over K v ∧ u * Q j + v * derivative (Q j) = C h := by
  choose P₀ e using fun j => defined_over_iff_map.1 (hP j).2
  choose Q u v h n h0 entry_condition n0 exists_monic_division_degree_bound sp using fun j => exists_trace_span_element (P₀ j) fun k => (hP j).1 (by rw [← e, k, Polynomial.map_zero])
  refine ⟨fun j => (Q j).map (up d K), up d K (∏ j, h j * (Q j).leadingCoeff), (map_ne_zero_iff _ eq_of_lift_congruent).2
    (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h0 j) (leadingCoeff_ne_zero.2 (entry_condition j))),
    compatible_iff_mem_range.2 ⟨_, rfl⟩, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => h j * (Q j).leadingCoeff) (Finset.mem_univ j)
  refine ⟨?_, defined_over_iff_map.2 ⟨_, rfl⟩, ⟨n j, n0 j, ?_⟩, _, _, defined_over_iff_map.2 ⟨C ((Q j).leadingCoeff * c) * u j, rfl⟩,
    defined_over_iff_map.2 ⟨C ((Q j).leadingCoeff * c) * v j, rfl⟩, ?_⟩
  · rw [leadingCoeff_map_of_injective eq_of_lift_congruent, hc]
    exact map_dvd _ ((dvd_mul_left _ _).mul_right _)
  · rw [← e, ← Polynomial.map_pow]
    exact Polynomial.map_dvd _ (exists_monic_division_degree_bound j)
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, ← map_C, hc, mul_assoc (h j),
      C_mul (a := h j), ← sp j]
    congr 1
    ring

def prime_bound_of_valuation_reduction (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ℂ :=
  P.eval₂ (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) y

theorem aeval_map_subtype_rename (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ev (P.map (up d K)) w y = prime_bound_of_valuation_reduction P w y := by
  rw [ev, prime_bound_of_valuation_reduction, Polynomial.map_map, eval_map]
  congr 1
  exact RingHom.ext (eval_lift_eq w)

variable [Fintype d] {a : d → ℂ}

def exists_congruent_lift_of_small_coordinates (K : Subfield ℂ) (a : d → ℂ) : MvPolynomial d K →+* Germ (𝓝 a) ℂ :=
  (Germ.coeRingHom _).comp (RingHom.pi fun w => (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ))

theorem exists_eventual_polynomial_relation {ψ : (d → ℂ) → ℂ} : analytic_germ_over K a ψ ↔ AnalyticAt ℂ ψ a ∧ ∃ P : Polynomial (MvPolynomial d K), P ≠ 0 ∧
    ∀ᶠ w in 𝓝 a, prime_bound_of_valuation_reduction P w (ψ w) = 0 := by
  refine and_congr_right fun _ => ⟨fun ⟨P, h0, h1, h2⟩ => ?_, fun ⟨P, h0, h2⟩ =>
    ⟨_, (Polynomial.map_ne_zero_iff eq_of_lift_congruent).2 h0, defined_over_iff_map.2 ⟨P, rfl⟩, by simpa only [aeval_map_subtype_rename] using h2⟩⟩
  obtain ⟨P, rfl⟩ := defined_over_iff_map.1 h1
  exact ⟨P, fun k => h0 (by rw [k, Polynomial.map_zero]), by simpa only [aeval_map_subtype_rename] using h2⟩

theorem polynomial_germ_algebra {ψ : (d → ℂ) → ℂ} : analytic_germ_over K a ψ ↔ AnalyticAt ℂ ψ a ∧
    @IsAlgebraic (MvPolynomial d K) _ _ _ (exists_congruent_lift_of_small_coordinates K a).toAlgebra (ψ : Germ (𝓝 a) ℂ) := by
  rw [exists_eventual_polynomial_relation]
  refine and_congr_right fun _ => exists_congr fun P => and_congr_right fun _ => ?_
  show _ ↔ P.eval₂ (exists_congruent_lift_of_small_coordinates K a) (Germ.coeRingHom _ ψ) = Germ.coeRingHom (𝓝 a) 0
  rw [exists_congruent_lift_of_small_coordinates, ← hom_eval₂]
  refine Iff.trans ?_ Germ.coe_eq.symm
  refine eventually_congr (Eventually.of_forall fun w => Eq.congr_left ?_)
  exact (hom_eval₂ P (RingHom.pi fun w => ((MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) : MvPolynomial d K →+* ℂ))
    (Pi.evalRingHom (fun _ => ℂ) w) ψ).symm

theorem analytic_at_aeval (p : MvPolynomial d K) (w : d → ℂ) : AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) w := by
  simp only [← eval_lift_eq]
  exact AnalyticOnNhd.eval_mvPolynomial _ w trivial

def analytic_function_subring (K : Subfield ℂ) (a : d → ℂ) : Subring ((d → ℂ) → ℂ) where
  carrier := {ψ | analytic_germ_over K a ψ}
  mul_mem' h k := by
    letI := (exists_congruent_lift_of_small_coordinates K a).toAlgebra
    exact polynomial_germ_algebra.2 ⟨h.1.mul k.1, (polynomial_germ_algebra.1 h).2.mul (polynomial_germ_algebra.1 k).2⟩
  add_mem' h k := by
    letI := (exists_congruent_lift_of_small_coordinates K a).toAlgebra
    exact polynomial_germ_algebra.2 ⟨h.1.add k.1, (polynomial_germ_algebra.1 h).2.add (polynomial_germ_algebra.1 k).2⟩
  neg_mem' h := by
    letI := (exists_congruent_lift_of_small_coordinates K a).toAlgebra
    exact polynomial_germ_algebra.2 ⟨h.1.neg, (polynomial_germ_algebra.1 h).2.neg⟩
  one_mem' := by
    letI := (exists_congruent_lift_of_small_coordinates K a).toAlgebra
    exact polynomial_germ_algebra.2 ⟨analyticAt_const, isAlgebraic_one⟩
  zero_mem' := by
    letI := (exists_congruent_lift_of_small_coordinates K a).toAlgebra
    exact polynomial_germ_algebra.2 ⟨analyticAt_const, isAlgebraic_zero⟩

theorem aeval_mem_analytic_subring (p : MvPolynomial d K) : (fun w => MvPolynomial.aeval w p) ∈ analytic_function_subring K a := by
  letI := (exists_congruent_lift_of_small_coordinates K a).toAlgebra
  exact polynomial_germ_algebra.2 ⟨analytic_at_aeval p a, isAlgebraic_algebraMap p⟩

theorem analytic_subring_mem_of_eventually_eq {φ ψ : (d → ℂ) → ℂ} (h : φ ∈ analytic_function_subring K a) (e : φ =ᶠ[𝓝 a] ψ) : ψ ∈ analytic_function_subring K a :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ k => k.2 ▸ k.1⟩

theorem inv_mem_rational_points {ψ : (d → ℂ) → ℂ} (h : ψ ∈ analytic_function_subring K a) (h0 : ψ a ≠ 0) : (fun w => (ψ w)⁻¹) ∈ analytic_function_subring K a := by
  obtain ⟨h1, P, h2, h3⟩ := exists_eventual_polynomial_relation.1 h
  refine exists_eventual_polynomial_relation.2 ⟨h1.inv h0, P.reverse, by simpa using h2, ?_⟩
  filter_upwards [h3, h1.continuousAt.eventually_ne h0] with w shifted_commutator_sandwich_eq_zero mul_106
  letI := invertibleOfNonzero mul_106
  exact (eval₂_reverse_eq_zero_iff _ (ψ w) P).2 shifted_commutator_sandwich_eq_zero

theorem valuation_reduction_mem_analytic_subring {ψ : (d → ℂ) → ℂ} (h : ψ ∈ analytic_function_subring K a) (P : Polynomial (MvPolynomial d K)) :
    (fun w => prime_bound_of_valuation_reduction P w (ψ w)) ∈ analytic_function_subring K a := by
  have := sum_mem (S := analytic_function_subring K a) (t := P.support) fun n _ => mul_mem (aeval_mem_analytic_subring (P.coeff n)) (pow_mem h n)
  convert this using 1
  funext w
  simp [prime_bound_of_valuation_reduction, eval₂_eq_sum, Polynomial.sum]

theorem eventually_zero_of_analytic_vanishing (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ analytic_function_subring K a) (h0 : ψ a = 0) :
    ∀ᶠ w in 𝓝 a, ψ w = 0 := by
  obtain ⟨-, P, h2, h3⟩ := exists_eventual_polynomial_relation.1 h
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h2 0
  rw [C_0, sub_zero] at e hR
  have : prime_bound_of_valuation_reduction R a (ψ a) ≠ 0 := by
    rw [h0, prime_bound_of_valuation_reduction, eval₂_at_zero]
    exact fun k => hR (X_dvd_iff.2 (ha.eq_zero_of_aeval_eq_zero _ k))
  filter_upwards [h3, (valuation_reduction_mem_analytic_subring h R).1.continuousAt.eventually_ne this] with w shifted_commutator_sandwich_eq_zero mul_106
  rw [e, prime_bound_of_valuation_reduction, eval₂_mul, eval₂_X_pow] at shifted_commutator_sandwich_eq_zero
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 shifted_commutator_sandwich_eq_zero).resolve_right mul_106)

theorem derivation_aeval_eq_fderiv (p : MvPolynomial d K) (z : d → ℂ) (D : Derivation ℚ ℂ ℂ) (hD : ∀ t ∈ K, D t = 0) :
    D (MvPolynomial.aeval z p) = fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z fun i => D (z i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : D (algebraMap K ℂ c) = 0 := hD c c.2
    simp [this]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rw [fderiv_fun_add (analytic_at_aeval p z).differentiableAt (analytic_at_aeval q z).differentiableAt]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    rw [fderiv_fun_mul (analytic_at_aeval p z).differentiableAt (differentiableAt_apply i z), (hasFDerivAt_apply i z).fderiv]
    rfl

theorem partial_derivative_mem_analytic_subring_1 [DecidableEq d] (p : MvPolynomial d K) (i : d) :
    (fun z => fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z (Pi.single i 1)) ∈ analytic_function_subring K a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact analytic_subring_mem_of_eventually_eq (zero_mem (analytic_function_subring K a)) (Eventually.of_forall fun z => by simp)
  | add p q hp hq =>
    refine analytic_subring_mem_of_eventually_eq (add_mem hp hq) (Eventually.of_forall fun z => ?_)
    simp only [map_add]
    rw [fderiv_fun_add (analytic_at_aeval p z).differentiableAt (analytic_at_aeval q z).differentiableAt]
    rfl
  | mul_X p j hp =>
    refine analytic_subring_mem_of_eventually_eq (add_mem (aeval_mem_analytic_subring (if j = i then p else 0)) (mul_mem (aeval_mem_analytic_subring (.X j)) hp))
      (Eventually.of_forall fun z => ?_)
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [fderiv_fun_mul (analytic_at_aeval p z).differentiableAt (differentiableAt_apply j z), (hasFDerivAt_apply j z).fderiv]
    by_cases h : j = i <;> simp [h]

theorem value_direct_sum_ge_log_card (P : Polynomial (MvPolynomial d K)) {ψ : (d → ℂ) → ℂ} {z : d → ℂ} (h : DifferentiableAt ℂ ψ z)
    (t : d → ℂ) : fderiv ℂ (fun w => prime_bound_of_valuation_reduction P w (ψ w)) z t = prime_bound_of_valuation_reduction (derivative P) z (ψ z) * fderiv ℂ ψ z t +
      ∑ n ∈ P.support, ψ z ^ n * fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w (P.coeff n)) z t := by
  have e : (fun w => prime_bound_of_valuation_reduction P w (ψ w)) = fun w => ∑ n ∈ P.support, MvPolynomial.aeval w (P.coeff n) * ψ w ^ n := by
    funext w
    simp [prime_bound_of_valuation_reduction, eval₂_eq_sum, Polynomial.sum]
  rw [e, (HasFDerivAt.fun_sum fun n _ => (analytic_at_aeval (P.coeff n) z).differentiableAt.hasFDerivAt.fun_mul
    (h.hasFDerivAt.pow n)).fderiv]
  simp [prime_bound_of_valuation_reduction, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem derivation_aeval_jet (P : Polynomial (MvPolynomial d K)) (z : d → ℂ) (y : ℂ) (D : Derivation ℚ ℂ ℂ) :
    D (prime_bound_of_valuation_reduction P z y) = prime_bound_of_valuation_reduction (derivative P) z y * D y + ∑ n ∈ P.support, y ^ n * D (MvPolynomial.aeval z (P.coeff n)) := by
  have e : prime_bound_of_valuation_reduction P z y = ∑ n ∈ P.support, MvPolynomial.aeval z (P.coeff n) * y ^ n := by
    simp [prime_bound_of_valuation_reduction, eval₂_eq_sum, Polynomial.sum]
  rw [e]
  simp [prime_bound_of_valuation_reduction, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem exists_simple_polynomial_relation_1 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ analytic_function_subring K a) :
    ∃ Q : Polynomial (MvPolynomial d K), prime_bound_of_valuation_reduction (derivative Q) a (ψ a) ≠ 0 ∧ ∀ᶠ w in 𝓝 a, prime_bound_of_valuation_reduction Q w (ψ w) = 0 := by
  obtain ⟨-, P, h2, h3⟩ := exists_eventual_polynomial_relation.1 h
  obtain ⟨Q, u, v, c, n, c0, -, -, ⟨s, hs⟩, e⟩ := exists_trace_span_element P h2
  have k : ∀ᶠ w in 𝓝 a, prime_bound_of_valuation_reduction Q w (ψ w) = 0 := h3.mono fun w k => by
    have := congrArg (fun R => prime_bound_of_valuation_reduction R w (ψ w)) hs
    simp only [prime_bound_of_valuation_reduction, eval₂_mul, eval₂_pow] at this k ⊢
    rw [k, zero_mul] at this
    exact eq_zero_of_pow_eq_zero this
  refine ⟨Q, fun com_109 => c0 (ha.eq_zero_of_aeval_eq_zero _ ?_), k⟩
  have shifted_commutator_sandwich_eq_zero := k.self_of_nhds
  have := congrArg (fun R => prime_bound_of_valuation_reduction R a (ψ a)) e
  simp only [prime_bound_of_valuation_reduction, eval₂_mul, eval₂_add, eval₂_C] at this com_109 shifted_commutator_sandwich_eq_zero
  rw [com_109, shifted_commutator_sandwich_eq_zero, mul_zero, mul_zero, add_zero] at this
  exact this.symm

theorem partial_derivative_mem_analytic_subring [DecidableEq d] (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ analytic_function_subring K a) (i : d) :
    (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ analytic_function_subring K a := by
  obtain ⟨Q, q0, bracket_quadratic_form_le⟩ := exists_simple_polynomial_relation_1 ha h
  refine analytic_subring_mem_of_eventually_eq (mul_mem (neg_mem (inv_mem_rational_points (valuation_reduction_mem_analytic_subring h (derivative Q)) q0)) (sum_mem (t := Q.support) fun n _ =>
    mul_mem (pow_mem h n) (partial_derivative_mem_analytic_subring_1 (Q.coeff n) i))) ?_
  filter_upwards [bracket_quadratic_form_le.eventually_nhds, h.1.eventually_analyticAt, (valuation_reduction_mem_analytic_subring h _).1.continuousAt.eventually_ne q0]
    with w shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have := value_direct_sum_ge_log_card Q mul_106.differentiableAt (Pi.single i 1)
  rw [(show (fun w => prime_bound_of_valuation_reduction Q w (ψ w)) =ᶠ[𝓝 w] fun _ => 0 from shifted_commutator_sandwich_eq_zero).fderiv_eq] at this
  simp only [Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at this
  field_simp
  linear_combination this

theorem derivation_apply_eq_fderiv (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ analytic_function_subring K a) (D : Derivation ℚ ℂ ℂ)
    (hD : ∀ t ∈ K, D t = 0) : D (ψ a) = fderiv ℂ ψ a fun i => D (a i) := by
  obtain ⟨Q, q0, bracket_quadratic_form_le⟩ := exists_simple_polynomial_relation_1 ha h
  have e1 := value_direct_sum_ge_log_card Q h.1.differentiableAt fun i => D (a i)
  have e2 := derivation_aeval_jet Q a (ψ a) D
  rw [(show (fun w => prime_bound_of_valuation_reduction Q w (ψ w)) =ᶠ[𝓝 a] fun _ => 0 from bracket_quadratic_form_le).fderiv_eq] at e1
  rw [bracket_quadratic_form_le.self_of_nhds, map_zero] at e2
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, ← derivation_aeval_eq_fderiv _ a D hD] at e1
  exact mul_left_cancel₀ q0 (by linear_combination e1 - e2)

theorem residue_condition_constant {t : ℂ} (h : t ∈ K) : (fun _ => t) ∈ analytic_function_subring K a := by
  exact analytic_subring_mem_of_eventually_eq (aeval_mem_analytic_subring (MvPolynomial.C (⟨t, h⟩ : K))) (Eventually.of_forall fun z => MvPolynomial.aeval_C _ _)

theorem coordinate_mem_analytic_subring (i : d) : (fun w => w i) ∈ analytic_function_subring K a := by simpa using aeval_mem_analytic_subring (K := K) (a := a) (MvPolynomial.X i)

end is_admissible_matrix.holds_for_admissible_forms.Q
