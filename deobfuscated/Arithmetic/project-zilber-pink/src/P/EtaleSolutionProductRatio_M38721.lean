import P.AevalPreservesCongruence_M51751
import P.AlgebraicIndependentOfAdjoinEqTop_M20937
import P.NumberFieldCoordinateConditions_M98241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.AnalyticPolynomialMaps
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.N.AnalyticDerivatives finite_scale_index.N.AnalyticContinuity_13 Metric MvPolynomial
open SiegelGeometry.Count_1 (matrix_intertwines_complexification Bou_100 BlockNormalFormConditions polynomial_expression_bound_map_of_monomials Germ)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)

section
variable {A W : Type} (ε : ℝ) (H : ℝ → A → W → Prop) (Res : A → W → Prop)
def prime_transform_condition (𝔊 : Set A) : Prop := ∃ C : ℝ, ∀ (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T → (∀ p ∈ S, p ∈ 𝔊 ∧ H T p (v p)) →
  C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res p (v p')
variable {ε H Res} {s t u : Set A}
theorem prime_transform_condition.exists_bounded_local_ideal_expansion (h : ∀ p, p ∉ s) : prime_transform_condition ε H Res s := ⟨0, fun T S v _ hS c => by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((zero_mul _).symm.trans_lt c))
  exact (h p (hS p hp).1).elim⟩
theorem prime_transform_condition.homogeneous_ideal_linear_specialization (h : prime_transform_condition ε H Res s) (k : prime_transform_condition ε H Res t) (c : u ⊆ s ∪ t) : prime_transform_condition ε H Res u := by
  classical
  obtain ⟨C, h⟩ := h
  obtain ⟨C', k⟩ := k
  refine ⟨C + C', fun T S v hT hS hc => ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (· ∈ s), Nat.cast_add, add_mul] at hc
  rcases lt_or_lt_of_add_lt_add hc with e | e
  · obtain ⟨p, hp, p', hp', r⟩ := h T _ v hT (fun p m => ⟨(Finset.mem_filter.1 m).2, (hS p (Finset.mem_filter.1 m).1).2⟩) e
    exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, r⟩
  · obtain ⟨p, hp, p', hp', r⟩ := k T _ v hT (fun p m => ⟨(c (hS p (Finset.mem_filter.1 m).1).1).resolve_left
      (Finset.mem_filter.1 m).2, (hS p (Finset.mem_filter.1 m).1).2⟩) e
    exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, r⟩
end

theorem exists_arithmetic_projector_family {Q : ℂ → Prop} (h : ∀ᶠ s in 𝓝 0, Q s) : ∃ r : ℂ, (∀ t ∈ ball (0 : ℂ) 1, Q (r * t)) ∧
    ∀ R : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, R (r * t)) → ∀ᶠ s in 𝓝 0, R s := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, fun t ht => hb _ ?_, fun R e => ?_⟩
  · rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with s hs
    rw [← mul_div_cancel₀ s (ofReal_ne_zero.2 hr.ne')]
    refine e _ ?_
    rw [mem_ball_zero_iff] at hs ⊢
    rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
theorem integral_of_derivation_valuation_bounds {κ : Type} [Fintype κ] {f : ℂ → κ → ℂ} {r : ℂ} (h : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f (r * t)) :
    SiegelGeometry.DifferentiablePointGerm fun t => f (r * t) := fun i t ht =>
  (DifferentiableAt.comp t (g := fun s => f s i) (f := fun t => r * t) (analytic_germ_iff_analytic_at.2 (h t ht) i).differentiableAt
    (by fun_prop)).differentiableWithinAt

theorem hom {κ : Type} {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem exists_polynomial_relations_of_integral {A κ : Type} [Fintype κ] {X V : Set A} {θ : A → κ → ℂ} (h : SiegelGeometry.F.Closed_1 X (SiegelGeometry.F.exists_valuation_comparison_family θ) V) :
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial κ ℂ), ∀ y ∈ X, ∀ x, SiegelGeometry.HomogeneousEliminationData x (θ y) → (y ∈ V ↔ ∀ i, eval x (Q i) = 0) := by
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨n, Q, hQ⟩ := SiegelGeometry.Count_1.exists_finite_equivalent_equations {Q : MvPolynomial κ ℂ | (∃ k, Q.IsHomogeneous k) ∧ (fun y => eval (θ y) Q) ∈ T}
  refine ⟨n, Q, fun y hy x ⟨s, s0, e⟩ => ?_⟩
  rw [hQ]
  refine ⟨fun m Q ⟨⟨k, hk⟩, q⟩ => ?_, fun m => ⟨hy, fun f hf => ?_⟩⟩
  · have : eval (θ y) Q = 0 := m.2 _ q
    rw [e, hom hk] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ s0)
  · obtain ⟨k, Q, hk, -, rfl⟩ := hT hf
    change eval (θ y) Q = 0
    rw [e, hom hk, m Q ⟨⟨k, hk⟩, hf⟩, mul_zero]

def eta_100 (q : ℂ) : ℂ := log q / (2 * Real.pi * I) - I
theorem analytic_local_inverse_exponential {u : ℂ} (h : ‖u‖ ≤ 1 / 4) :
    eta_100 (exp (2 * Real.pi * I * (u + I))) = u ∧ AnalyticAt ℂ eta_100 (exp (2 * Real.pi * I * (u + I))) := by
  have i : (2 * Real.pi * I * (u + I)).im = 2 * Real.pi * u.re := by simp
  have b := abs_le.1 ((abs_re_le_norm u).trans h)
  have p := Real.pi_pos
  have c : (2 * Real.pi * I * (u + I)).im < Real.pi := by rw [i]; nlinarith
  have l := log_exp (x := 2 * Real.pi * I * (u + I)) (by rw [i]; nlinarith) c.le
  refine ⟨by rw [eta_100, l, mul_div_cancel_left₀ _ two_pi_I_ne_zero, add_sub_cancel_right], ((analyticAt_clog
    (mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero _⟩)).div analyticAt_const two_pi_I_ne_zero).sub analyticAt_const⟩
  rw [← log_im, l]
  exact c.ne

section
variable {m k : ℕ} (M : ℕ) (r : ℝ)
def P (ζ : Fin (m + k) → ℂ) : (Fin m → ℂ) × (Fin k → ℂ) :=
  (fun j => 2 * M * ζ (Fin.castAdd k j) - I * r, fun i => ζ (Fin.natAdd m i) - I)
theorem local_sections_pair {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {ζ : X → Fin (m + k) → ℂ} (h : local_section_family_1 𝓡 ζ) :
    (local_section_family_1 𝓡 fun x => (P M r (ζ x)).1) ∧ local_section_family_1 𝓡 fun x => (P M r (ζ x)).2 :=
  ⟨fun _ => sub_mem (mul_mem (𝓡.algebraMap_mem (2 * M)) (h _)) (𝓡.algebraMap_mem (I * r)),
    fun _ => sub_mem (h _) (𝓡.algebraMap_mem I)⟩
theorem projection_continuous : Continuous (P (m := m) (k := k) M r) := by unfold P; fun_prop
theorem add_head_shift (ζ : Fin (m + k) → ℂ) {s : Fin (m + k) → ℂ} (h : ∀ i, s (Fin.natAdd m i) = 0) :
    P M r (ζ + s) = ((2 * M : ℂ) • fun j => s (Fin.castAdd k j), 0) + P M r ζ :=
  Prod.ext (funext fun j => by simp [P]; ring) (funext fun i => by simp [P, h])
variable {M} (h : 0 < M)
include h
theorem integer_exponent_data : (2 * M : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 h.ne')
theorem projection_injective : Function.Injective (P (m := m) (k := k) M r) := fun ζ ζ' e => funext (Fin.addCases
  (fun j => mul_left_cancel₀ (integer_exponent_data h) (sub_left_injective (congrFun (congrArg Prod.fst e) j)))
  fun i => sub_left_injective (congrFun (congrArg Prod.snd e) i))
theorem projection_surjective_1 : Function.Surjective (P (m := m) (k := k) M r) := fun p =>
  ⟨Fin.addCases (fun j => (p.1 j + I * r) / (2 * M)) fun i => p.2 i + I,
    Prod.ext (funext fun j => by simp [P, mul_div_cancel₀ _ (integer_exponent_data h)]) (funext fun i => by simp [P])⟩
variable {r} {ζ : Fin (m + k) → ℂ} {t : Fin m → ℝ} (e : ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r)
include e
theorem mab_100 : (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ) - I * (r / (2 * M) : ℝ)‖ ≤ r / (2 * M)) ∧
    ‖(P M r ζ).2‖ < r := by
  refine ⟨fun j => ?_, by simpa using (norm_snd_le _).trans_lt e⟩
  have := ((norm_le_pi_norm _ j).trans (norm_fst_le _)).trans_lt e
  have c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  rw [le_div_iff₀' (by positivity), show (2 * M : ℝ) = ‖(2 * M : ℂ)‖ by simp, ← norm_mul]
  refine le_of_eq_of_le (congrArg _ ?_) this.le
  simp [P]
  field_simp
  ring
theorem box (tendsto_inv_pow_at_top_zero : 0 < r) (r1 : r ≤ 1 / 4) (ht : ∀ j, 0 ≤ t j) : (∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ 1) ∧
    (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) ∧ (∀ i, ‖ζ (Fin.natAdd m i)‖ ≤ 2) ∧
      ∀ j, -r < ((P M r ζ).1 j).im := by
  obtain ⟨a, b⟩ := mab_100 h e
  have b' : ∀ i, ‖ζ (Fin.natAdd m i) - I‖ < r := fun i => (norm_le_pi_norm (P M r ζ).2 i).trans_lt b
  have FreeGradedGenerators : (1 : ℝ) ≤ M := by exact_mod_cast h
  have s : r / (2 * M) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have s0 : 0 ≤ r / (2 * M) := by positivity
  have c1 : ∀ j, 0 ≤ (ζ (Fin.castAdd k j)).im ∧ |(ζ (Fin.castAdd k j)).re| ≤ 1 := fun j => by
    have t0 : 0 ≤ t j / (2 * M) := div_nonneg (ht j) (by positivity)
    have u := (abs_le.1 ((abs_im_le_norm _).trans (a j))).1
    have v := (abs_re_le_norm _).trans (a j)
    simp only [sub_im, sub_re, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
      zero_add] at u v
    exact ⟨by linarith, v.trans s⟩
  have c2 : ∀ i, 0 ≤ (ζ (Fin.natAdd m i)).im ∧ |(ζ (Fin.natAdd m i)).re| ≤ 1 := fun i => by
    have u := (abs_lt.1 ((abs_im_le_norm _).trans_lt (b' i))).1
    have v := (abs_re_le_norm _).trans_lt (b' i)
    simp only [sub_im, sub_re, I_re, I_im, sub_zero] at u v
    exact ⟨by linarith, by linarith⟩
  refine ⟨Fin.addCases c1 c2, fun j => (norm_le_norm_sub_add _ _).trans (add_le_add (a j) le_rfl |>.trans ?_),
    fun i => (norm_le_norm_sub_add _ I).trans (by rw [norm_I]; linarith [b' i]), fun j => ?_⟩
  · rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg s0]
    linarith
  · have u := (abs_lt.1 ((abs_im_le_norm _).trans_lt (((norm_le_pi_norm _ j).trans (norm_fst_le _)).trans_lt e))).1
    simp only [Prod.fst_add, Pi.add_apply, Pi.neg_apply, add_im, neg_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul,
      zero_add] at u
    linarith [ht j]
end

def polynomial_function_subalgebra (σ : Type) : Subalgebra ℂ ((σ → ℂ) → ℂ) where
  carrier := {f | ∃ Q : MvPolynomial σ ℂ, ∀ x, eval x Q = f x}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, fun x => by rw [map_mul, ha, hb]; rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun x => by rw [map_add, ha, hb]; rfl⟩
  algebraMap_mem' c := ⟨C c, fun _ => eval_C c⟩
def exists_invertible_matrix_of_embeddings {n : ℕ} (d : Fin n × Fin n → ℂ) : transform_compatible n ℂ := of fun i j => d (i, j)

variable {D : IsHypersurfacePresentation} (a : D.CompactDomainData) {k : ℕ} (ξ : Fin k → complex_coordinate_condition D.n ℂ) (M : ℕ) (r : ℝ) (x₀ : complex_coordinate_condition D.n ℝ)
theorem rel : ∃ R : (Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n) → MvPolynomial ((Fin D.n × Fin D.n) ⊕ Fin (a.m + k)) ℂ,
    ∀ d ζ, Bou_100 R d ζ ↔ D.weighted_witt_matrix_condition (transfer_derivation_bounds (G a ξ (P M r ζ)) * exists_invertible_matrix_of_embeddings d * G a ξ (P M r ζ)) x₀ := by
  obtain ⟨p1, p2⟩ := local_sections_pair M r (𝓡 := polynomial_function_subalgebra ((Fin D.n × Fin D.n) ⊕ Fin (a.m + k))) (ζ := fun x j => x (.inr j))
    fun j => ⟨X _, fun _ => eval_X _⟩
  have g := theta_conjugation_of_local_sections a ξ p1 p2
  have v := ((((theta_conjugation_relation.const (scaled_mul_mem_filtration D.L ℂ)⁻¹).mul g.trdeg_of_independent_coordinate_polynomials).mul (theta_conjugation_relation.const (scaled_mul_mem_filtration D.L ℂ))).mul (B := fun x => exists_invertible_matrix_of_embeddings fun e => x (.inl e))
    fun i j => ⟨X (.inl (i, j)), fun _ => eval_X _⟩).mul g
  choose has_maximal_galois_displacement h1 using ((theta_conjugation_relation.const (D.pm x₀)).mul v).mul (theta_conjugation_relation.const (1 - D.pm x₀))
  choose weighted_value_condition h2 using ((theta_conjugation_relation.const (1 - D.exi_101 x₀)).mul v).mul (theta_conjugation_relation.const (D.exi_101 x₀))
  refine ⟨Sum.elim (fun e => has_maximal_galois_displacement e.1 e.2) fun e => weighted_value_condition e.1 e.2, fun d ζ => ?_⟩
  simp only [SiegelGeometry.Count_1.Bou_100, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, h1, h2]
  exact and_congr Matrix.ext_iff Matrix.ext_iff

theorem translate_eq_phase_mul (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (z : Fin a.m → ℂ) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    G a ξ ((z, 0) + p) = D.e2 (a.complex_linear_combination_1 z) * G a ξ p := by
  rw [G, G, Prod.fst_add, Prod.snd_add, zero_add, (weighted_projectors_mul_inverse D).2.1, mul_assoc]

theorem valuation_det_le_of_span : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : complex_coordinate_condition D.n ℂ) (v : Mie_100 D.n) i j,
    ‖(ad D.L ℂ w * of v - of v * ad D.L ℂ w) i j‖ ≤ c * ‖w‖ * ‖v‖ := by
  let β : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Mie_100 D.n →ₗ[ℂ] Mie_100 D.n := (((LinearMap.mul ℂ (transform_compatible D.n ℂ) - (LinearMap.mul ℂ (transform_compatible D.n ℂ)).flip) ∘ₗ
    matrix_to_derivation_polynomial D.L ℂ).compl₂ (ofLinearEquiv ℂ).toLinearMap).compr₂ (ofLinearEquiv ℂ).symm.toLinearMap
  let β' : complex_coordinate_condition D.n ℂ →L[ℂ] Mie_100 D.n →L[ℂ] Mie_100 D.n :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ β)
  exact ⟨_, norm_nonneg β', fun w v i j =>
    ((norm_le_pi_norm (β' w v i) j).trans (norm_le_pi_norm (β' w v) i)).trans (β'.le_opNorm₂ w v)⟩

def weighted_polynomial_submodule_of_lattice_pairs (v : transform_compatible D.n ℤ) : (Fin D.n × Fin D.n) ⊕ Fin k → Fin (a.m + k) → ℤ :=
  Sum.elim (fun e => Fin.addCases (fun j => (ad D.L ℤ (a.N j) * v - v * ad D.L ℤ (a.N j)) e.1 e.2) fun _ => 0)
    fun i => Pi.single (Fin.natAdd a.m i) 1
theorem fraction_generator_inr (v : transform_compatible D.n ℤ) (s : Fin (a.m + k) → ℂ) (i : Fin k) : polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) s (.inr i) = s (Fin.natAdd a.m i) := by
  simp only [polynomial_expression_bound_map_of_monomials, weighted_polynomial_submodule_of_lattice_pairs, Sum.elim_inr, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem weighted_matrix_commutator_formula (v : transform_compatible D.n ℤ) (s : Fin (a.m + k) → ℂ) (i j : Fin D.n) : polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) s (.inl (i, j)) =
    (ad D.L ℂ (graph_coordinates a ℂ fun j => s (Fin.castAdd k j)) * v.map (Int.cast : ℤ → ℂ) -
      v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ (graph_coordinates a ℂ fun j => s (Fin.castAdd k j))) i j := by
  rw [show v.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix v from rfl, ad_graph_coordinates_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, ← map_mul,
    ← map_sub]
  simp only [polynomial_expression_bound_map_of_monomials, weighted_polynomial_submodule_of_lattice_pairs, Sum.elim_inl, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem uniform_complex_box_bound (hM : 0 < M) (B : ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (v : transform_compatible D.n ℤ) (T : ℝ), 1 ≤ T → (∀ i j, |(v i j : ℝ)| ≤ T) →
    ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.complex_structure_intertwine y = D.complex_structure_intertwine y * v.map (Int.cast : ℤ → ℂ) → ‖polynomial_expression_bound_map_of_monomials (weighted_polynomial_submodule_of_lattice_pairs a v) ζ‖ ≤ c * T := by
  obtain ⟨c, c0, hc⟩ := valuation_det_le_of_span (D := D)
  obtain ⟨c', hc'⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : complex_coordinate_condition D.n ℝ) |B|)).exists_bound_of_continuousOn (f := fun p => graph_coordinates a ℂ p.1 + (I / M) • block_mem_lie_algebra_iff p.2)
      ((((graph_coordinates a ℂ).continuous_of_finiteDimensional.comp continuous_fst).add (by unfold block_mem_lie_algebra_iff; fun_prop)).continuousOn)
  have c1 : 0 ≤ c * |c'| := by positivity
  refine ⟨2 + c * |c'|, by linarith, fun v T hT wed_100 ζ t y h1 h2 h3 h4 => (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_⟩
  rintro (⟨i, j⟩ | i)
  · have w := (hc' (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1),
      mem_closedBall_zero_iff.2 h3⟩).trans (le_abs_self _)
    have e : (graph_coordinates a ℂ fun j => ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)) +
        (I / M) • block_mem_lie_algebra_iff (y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = (graph_coordinates a ℂ fun j => ζ (Fin.castAdd k j)) + (I / M) • block_mem_lie_algebra_iff y := by
      funext i
      simp only [graph_coordinates_eq_sum, block_mem_lie_algebra_iff, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
        Finset.mul_sum]
      rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      push_cast
      ring
    have n : ‖(fun i j => (v i j : ℂ) : Mie_100 D.n)‖ ≤ T := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (wed_100 i j)
    rw [e] at w
    have b := (hc _ _ i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left w c0) n (norm_nonneg _) c1)
    rw [show of (fun i j => (v i j : ℂ)) = v.map (Int.cast : ℤ → ℂ) from rfl, ad_eq_structure_matrix, map_add, map_smul, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← complex_structure_intertwine, h4, add_sub_add_right_eq_sub, ← weighted_matrix_commutator_formula] at b
    nlinarith
  · rw [fraction_generator_inr]
    nlinarith [h2 i]

end finite_scale_index.N.AnalyticPolynomialMaps
