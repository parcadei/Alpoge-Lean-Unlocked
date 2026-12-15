import P.ExistsPrimeLeOfDerivativeDetNotMem_M31542
import P.ArithmeticAction_M01580
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition)
noncomputable section
variable {τ : Type}

theorem eventually_exists_choice {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in root_coroot_span, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in root_coroot_span, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem dvd_of_map_dvd {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_homogeneous_polynomial_transfer (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [eval_map_algebra_map_eq_aeval, eval_map_algebra_map_eq_aeval, shifted_commutator_sandwich_eq_zero, shifted_commutator_sandwich_eq_zero, ← (mul_106 r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ com_109]
theorem prime_of_map_prime {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (dvd_of_map_dvd s) (dvd_of_map_dvd s)⟩
theorem iterate_scalar_invariance {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (analytic_at_of_local_condition : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (cont_diff_at_smul_fderiv_apply : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b analytic_at_of_local_condition)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ analytic_at_of_local_condition, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact cont_diff_at_smul_fderiv_apply _ _ ((it b x).1 hx)

namespace UltrafilterSpecialization
variable {δ : ℕ} (S : UltrafilterSpecialization δ)
abbrev valuation_nat_eq_one_of_comap_eq (n : ℕ) (y : τ → S.extended_coordinate_values) : τ → base_field := exi_110 n fun i => (y i : Q)
theorem eventually_specialize_eval (y : τ → S.extended_coordinate_values) (A : MvPolynomial τ S.extended_coordinate_values) :
    ∀ᶠ n in root_coroot_span, exists_finite_level_representatives ((eval y A : S.extended_coordinate_values) : Q) n = eval (S.valuation_nat_eq_one_of_comap_eq n y) (S.smooth_mollifier_commutator_deriv_bound n A) := by
  rw [S.coe_eval_eq_eval_map]; exact S.eval_sequence_specialization _ A
theorem specialization_eval_eq_zero {y : τ → S.extended_coordinate_values} {A : MvPolynomial τ S.extended_coordinate_values} : eval y A = 0 ↔ ∀ᶠ n in root_coroot_span, eval (S.valuation_nat_eq_one_of_comap_eq n y) (S.smooth_mollifier_commutator_deriv_bound n A) = 0 := by
  rw [← S.polynomial_window_estimate, ← S.coe_eval_eq_eval_map]; exact ZeroMemClass.coe_eq_zero.symm
theorem eq_of_eventually_specialize_eq {y y' : τ → S.extended_coordinate_values} (h : ∀ᶠ n in root_coroot_span, S.valuation_nat_eq_one_of_comap_eq n y = S.valuation_nat_eq_one_of_comap_eq n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (finite_level_representatives_congr.2 (h.mono fun _ a => congrFun a i))
theorem exists_complex_zero_of_prime {y : τ → S.extended_coordinate_values} (h : y ≠ 0) : ∀ᶠ n in root_coroot_span, S.valuation_nat_eq_one_of_comap_eq n y ≠ 0 :=
  reduction_ne_zero_of_even fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem exists_eventual_representative [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.extended_coordinate_values, ∀ᶠ n in root_coroot_span, S.valuation_nat_eq_one_of_comap_eq n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := exists_germ_representatives fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.mem_algebraic_closure_of_eventually_mem_range (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem eventually_valuation_eq_one {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.extended_coordinate_values} {G : ℕ → τ' → MvPolynomial τ base_field}
    (h : ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (F i) = G n i) (t : τ → S.extended_coordinate_values) :
    ∀ᶠ n in root_coroot_span, S.valuation_nat_eq_one_of_comap_eq n (fun i => eval t (F i)) = fun i => eval (S.valuation_nat_eq_one_of_comap_eq n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.eventually_specialize_eval t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem exists_smul_of_eventually_proportional {t t' : τ → S.extended_coordinate_values} (t0 : t ≠ 0) (h : ∀ᶠ n in root_coroot_span, ∃ c : base_field, S.valuation_nat_eq_one_of_comap_eq n t' = c • S.valuation_nat_eq_one_of_comap_eq n t) :
    ∃ c : S.extended_coordinate_values, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (finite_level_representatives_congr.2 (by
    filter_upwards [h, level_representative_mul (t' l : Q) (t i), level_representative_mul (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : exists_finite_level_representatives (t' l : Q) n = c * exists_finite_level_representatives (t l : Q) n := congrFun a l
    have v : exists_finite_level_representatives (t' i : Q) n = c * exists_finite_level_representatives (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem eventually_affine_height_eq : ∀ᶠ n in root_coroot_span, ∀ x : finite_coordinate_space (S.d n).K 1, affineHeight_1 ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (ValuedFieldExtensions_6.affine_height_embedding_1 (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (map_ad_intertwiner _ x)
theorem exists_small_power_specialization [Fintype τ] {t : τ → S.extended_coordinate_values} (h : ∀ᶠ n in root_coroot_span, affineHeight_1 (S.valuation_nat_eq_one_of_comap_eq n t) ≤ (S.d n).τ) :
    ∃ (c : S.extended_coordinate_values) (y : τ → S.exists_adic_lifting_threshold), t = c • S.exists_adic_lifting_threshold.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : weighted_degree_sequence_condition (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.algebraic_coordinate_data_adjusted).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (mem_weighted_bound_iff_representation S.algebraic_coordinate_data_adjusted).2 (k.hol_100 S.algebraic_coordinate_data_adjusted l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem eventually_kronecker_norm_lt (j : ℤ) : ∀ᶠ n in root_coroot_span, S.norm_kronecker_eq_mul n j < 3 * (S.d n).J := (S.index_add_and_le_double j 1).mono fun n h => by omega
theorem shifted_index_eq_add (n j : ℕ) : S.norm_kronecker_eq_mul n j = S.j₀ n + j := by simp only [norm_kronecker_eq_mul]; omega
theorem eval_coordinate_substitution_2 {j : ℤ} {z : polynomial_jacobian_condition_1 → S.extended_coordinate_values} (h : z ∈ S.Y j) : ∀ᶠ n in root_coroot_span, ∃ x ∈ (S.d n).C.X (S.norm_kronecker_eq_mul n j),
    S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inl) = fun i => eval (S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem exists_independent_subfamily_span_eq (j : ℤ) (H : ℕ → GeneratedDegreeBound base_field 1) (h : ∀ᶠ n in root_coroot_span, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in root_coroot_span, eval (S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := eventually_exists_choice (p := fun n (x : finite_coordinate_space (S.d n).K 1) => x ∈ (S.d n).C.X (S.norm_kronecker_eq_mul n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.eventually_kronecker_norm_lt j, uniform_threshold_of_eventually 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (general_position_iff.1 ((map_gen (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.exists_eventual_representative fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.norm_kronecker_eq_mul n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(eval_map_algebra_map_eq_aeval _ _ _).symm, rfl]
  · rw [show S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem matrix_condition_of_eq_one (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) (u : S.field_extension_condition_6) : LieGeneratingWeights (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.exists_independent_subfamily_span_eq 0 (fun n => bind₁ (S.ι n 0) (S.smooth_mollifier_commutator_deriv_bound n G)) (by
    filter_upwards [S.eventually_representative_ne_zero g.1, u.eventually_gt_atTop G.totalDegree, S.eventually_kronecker_norm_lt 0, uniform_threshold_of_eventually G.totalDegree] with n a b c d
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (S.homogeneous_of_iterated_operator g.2 n) a
    have p := S.thi_100 n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.homogeneous_of_iterated_operator g.2 n).aeval _ p.hom.1⟩
    rw [← mul_106, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((homogeneous_descent_of_ratio_generation _ _ _ _ p).1 _ shifted_commutator_sandwich_eq_zero).1 z) a)
  refine ⟨z, a, fun e => ((S.specialization_eval_eq_zero.1 e).and ((S.eval_coordinate_substitution_2 a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [eval_bind_2, ← y, x]
theorem prime_family_of_differential_condition (j : ℤ) (G : GeneratedDegreeBound S.extended_coordinate_values 1) (g : CommonFormallyEtaleHypersurfaceChart G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.exists_independent_subfamily_span_eq j (fun n => S.smooth_mollifier_commutator_deriv_bound n G) (((S.eventually_representative_ne_zero g.1).and (uniform_threshold_of_eventually G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).one_le_log_norm_discr_sum), S.homogeneous_of_iterated_operator g.2 n⟩)
  exact ⟨z, a, fun e => ((S.specialization_eval_eq_zero.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem exists_bounded_integral_realization (j : ℤ) {b : ℕ} (h : ∀ᶠ n in root_coroot_span, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → GeneratedDegreeBound S.extended_coordinate_values 1) (q : GeneratedDegreeBound S.extended_coordinate_values 2),
    (m ≤ b ∧ IntegralFieldRealization m ι q) ∧ (∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n q = map (S.d n).σ ((S.d n).C.C (S.norm_kronecker_eq_mul n j)).q := by
  obtain ⟨m, combine_algebra_blocks, hm⟩ := eventually_eq_of_finite h
  choose ι hι using fun i => S.exists_representative_of_bounded_degree (fun n => ((S.d n).C.C (S.norm_kronecker_eq_mul n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.exists_representative_of_bounded_degree (fun n => ((S.d n).C.C (S.norm_kronecker_eq_mul n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨combine_algebra_blocks, ⟨fun i => S.homogeneous_of_eventually_homogeneous ((hι.and hm).mono fun n a => ?_), S.homogeneous_of_eventually_homogeneous ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, prime_of_map_prime (algebraMap S.extended_coordinate_values Q) (prime_iff_eventually_prime.2 (hq.mono fun n a => ?_)), S.eq_iff_eventually_eq_representatives.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.thi_100 n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.thi_100 n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.exists_complex_zero_of_prime t0).and (hι.and (eventually_all.2 fun i => S.specialization_eval_eq_zero.1 (z i)))).exists
    exact a ((S.thi_100 n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.smooth_mollifier_commutator_deriv_bound n q)
    rw [a]; exact (S.thi_100 n j).prime
  · filter_upwards [hι, hq, S.specialization_commutes_with_substitution ι q] with n a c d
    rw [d, _root_.funext a, c, (S.thi_100 n j).on, smooth_mollifier_commutator_deriv_bound, map_zero, derivation_series_zero]

theorem exists_scaled_comparison_maps (j : ℤ) : ∃ (φ φ' : E291425.DifferentialLieComparison S.extended_coordinate_values 1) (r : S.extended_coordinate_values), (∀ i, GeneratedFunctionAlgebra S.exists_adic_lifting_threshold (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.norm_kronecker_eq_mul n j)).F i) := by
  have st := (S.eventually_kronecker_norm_lt j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := eventually_eq_of_finite (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.thi_100 n j).localized_indicator_weight_sub_eq)
  obtain ⟨φ, -, hφ⟩ := S.eventually_specialize_family e0 he fun n => (S.d n).C.φ (S.norm_kronecker_eq_mul n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : DifferentialLieComparison S.extended_coordinate_values 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.linear_apply_ne_zero x0 (_root_.funext h)⟩, rfl⟩
  have g : GeneralPosition_1 (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (finite_coordinate_space S.extended_coordinate_values 1)) := general_position_iff.2 fun G m a _ c => by_contra fun z =>
    (S.prime_family_of_differential_condition j G (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, tendsto_inv_pow_at_top_zero, hr⟩ := ψ.ten_variable_degree_induction S.exists_adic_lifting_threshold.subtype (X := {x | ∃ (c : S.extended_coordinate_values) (y : finite_coordinate_space S.exists_adic_lifting_threshold 1),
      ψ.arithmeticAction_1 (S.exists_adic_lifting_threshold.subtype ∘ x) = c • S.exists_adic_lifting_threshold.subtype ∘ y}) ((map_gen S.exists_adic_lifting_threshold.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in root_coroot_span, S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr) ≠ 0 ∧ affineHeight_1 (S.valuation_nat_eq_one_of_comap_eq n (z ∘ .inr)) ≤ (S.d n).τ ∧
        affineHeight_1 (S.valuation_nat_eq_one_of_comap_eq n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.eval_coordinate_substitution_2 hz, S.eventually_kronecker_norm_lt j, st, S.eventually_affine_height_eq, S.eventually_valuation_eq_one hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack
      obtain ⟨c, c0, hc⟩ := le_one_sub_inv_mul.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [iterate_ack_le_higher_ack, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (iterate_two_pow_le_ack x).trans_le lo.2, ?_⟩
      exact ((congrArg affineHeight_1 (DifferentialLieComparison.witt_map_action _ (S.d n).σ x)).trans ((iterate_two_pow_le_ack _).trans (commutator_map_smul _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.exists_small_power_specialization (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.exists_small_power_specialization (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (representation_of_zero_constraints (K := base_field))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have spe_100 : S.exists_adic_lifting_threshold.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [spe_100, DifferentialLieComparison.matrix_action_smul, mul_smul, ← e2]; rfl⟩, spe_100⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.common_zero_eq_zero y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left tendsto_inv_pow_at_top_zero⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : E291425.DifferentialLieComparison S.extended_coordinate_values 2} (hf : S.differential_comparison_condition f)
include hf
theorem differential_comparison_condition.con_101 (j : ℕ) {ι ι' : Fin 3 → GeneratedDegreeBound S.extended_coordinate_values 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (ι i) = S.ι n j i) (h' : ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : E291425.DifferentialLieComparison S.extended_coordinate_values 1, (∀ i, GeneratedFunctionAlgebra S.exists_adic_lifting_threshold (φ.F i)) ∧ ∃ c : S.extended_coordinate_values, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.exists_scaled_comparison_maps j
  obtain ⟨c, hc⟩ := eventually_exists_choice ((S.eventually_kronecker_norm_lt j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.exists_eventual_representative fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.eq_iff_eventually_eq_representatives.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.specialization_commutes_with_substitution φ.F (ι' i), S.bordered_matrix_mul (C (γ ())) (bind₁ ι (f.F i)),
      S.eventually_specialize_constant (τ := Fin (1 + 1)) (γ ()), S.specialization_commutes_with_substitution ι (f.F i)] with n evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data hlo_149 assemble_block_matrix h_loc_24637
    have := congrArg (map (S.d n).σ) (par_102 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [ideal_polynomial_data, hlo_149, assemble_block_matrix, h_loc_24637, _root_.funext evr_100, blm_100, _root_.funext def_100, polynomial_matrix_data_1, show exists_finite_level_representatives (γ () : Q) n = (S.d n).σ (c n) from congrFun auxiliary_height_bound (),
      UltrafilterSpecialization.ι, show S.norm_kronecker_eq_mul n (j + 1 : ℕ) = S.norm_kronecker_eq_mul n j + 1 by rw [shifted_index_eq_add, shifted_index_eq_add, add_assoc]]
    exact this)
  rw [E291425.DifferentialLieComparison.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact E291425.aeval_smul_of_homogeneous_3 (hm i) (C r) φ.F
theorem differential_comparison_condition.eventually_common_zero_condition {l : ℕ} {Z : Finset (GeneratedDegreeBound S.extended_coordinate_values 2)} (analytic_at_of_local_condition : 0 < l) (ne : Z.Nonempty) (exists_valuation_comparison_family : ∀ G ∈ Z, CommonFormallyEtaleHypersurfaceChart G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).cont_diff_at_complex_linear_apply y) G = 0) : ∀ᶠ n in root_coroot_span, ∀ x,
      (∀ G ∈ Z, eval x (S.smooth_mollifier_commutator_deriv_bound n G) = 0) → embedded_point_condition (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, symmetric_shear_conjugation⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, CommonFormallyEtaleHypersurfaceChart H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) CommonFormallyEtaleHypersurfaceChart (fun _ _ => CommonFormallyEtaleHypersurfaceChart.mul)
      (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).singular_etale_pull_degree (exists_valuation_comparison_family _ symmetric_shear_conjugation)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.extended_coordinate_values) G, eval y ((f.pow l).pull G) = eval ((f.pow l).cont_diff_at_complex_linear_apply y) G := fun y G => (f.pow l).aeval_pull y G
  filter_upwards [S.eventually_representative_ne_zero h1.1, uniform_threshold_of_eventually H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => power_series_map_dvd.1 (_root_.map_dvd (map (algebraMap S.extended_coordinate_values Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.exists_prime_le_of_derivative_det_not_mem (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.exists_prime_le_of_derivative_det_not_mem (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data x hx g
  refine g ⟨_, _, evr_100, S.homogeneous_of_iterated_operator h1.2 n, blm_100, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := iterate_scalar_invariance (Z := fun y => ∀ G ∈ Z, eval y (S.smooth_mollifier_commutator_deriv_bound n G) = 0) analytic_at_of_local_condition
    (fun y => ⟨fun h G s => (def_100 G s y).symm.trans (polynomial_matrix_data_1 G s y h), fun h G s => ideal_polynomial_data G s y
      (Finset.forall_mem_image.2 fun G' s' => (def_100 G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [eval_smul_of_homogeneous (S.homogeneous_of_iterated_operator (exists_valuation_comparison_family G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := eval_smul_of_homogeneous (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((par_102 r (Finset.mem_range.2 r1) y).trans (r2 _ symmetric_shear_conjugation)).symm.dvd.trans
    (_root_.map_dvd (eval y) (auxiliary_height_bound r (Finset.mem_range.2 r1))))
theorem differential_comparison_condition.tendsto_of_flat_valuation_transfer (j : ℤ) {ι : Fin 3 → GeneratedDegreeBound S.extended_coordinate_values 1} (h : ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (ι i) = S.ι n j i) : One f ι := by
  intro l Z analytic_at_of_local_condition ne exists_valuation_comparison_family inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.extended_coordinate_values, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in root_coroot_span,
      embedded_point_condition (S.d n).f (S.d n).σ n (((S.d n).C.C (S.norm_kronecker_eq_mul n j)).field_range_le_of_ratios_generate (S.valuation_nat_eq_one_of_comap_eq n t)) := fun t z => by
    filter_upwards [hf.eventually_common_zero_condition analytic_at_of_local_condition ne exists_valuation_comparison_family inv, S.eventually_valuation_eq_one h t, (eventually_all_finset Z).2 fun G s => S.specialization_eval_eq_zero.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.integral_generator_mod_prime]
    exact a _ c
  refine S.exists_smul_of_eventually_proportional t0 ?_
  filter_upwards [S.eventually_kronecker_norm_lt j, S.exists_complex_zero_of_prime t0, S.exists_complex_zero_of_prime t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end UltrafilterSpecialization

theorem number_field_polynomial_specialization : evaluation_height_condition := fun homogeneous_descent_of_ratio_generation fx δ S f hf => by
  refine ⟨S.matrix_condition_of_eq_one homogeneous_descent_of_ratio_generation, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.exists_bounded_integral_realization j (b := δ * b) (((S.exists_group_factorization j).and (eventually_not_of_not_eventually hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [UltrafilterSpecialization.m, show S.norm_kronecker_eq_mul n 0 = S.j₀ n from S.shifted_index_eq_add n 0] at this
    rw [UltrafilterSpecialization.m, S.shifted_index_eq_add]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ evr_100 blm_100 using fun j => hf.con_101 j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (blm_100 j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, evr_100, fun i j d => ?_, fun j => hf.tendsto_of_flat_valuation_transfer j (a2 j),
    fun j => ⟨fun z hz => S.eq_of_eventually_specialize_eq ?_, S.prime_family_of_differential_condition j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, curve_point_vanishing_of_fiber_hypotheses⟩, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := ((power_series_map_dvd.1 (_root_.map_dvd (map (algebraMap S.extended_coordinate_values Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.eventually_kronecker_norm_lt i).and (S.eventually_kronecker_norm_lt j)))).exists
    have := (S.d n).C.ne _ integer_ring_criterion_of_saturation.le _ curve_point_bound_of_auxiliary_bounds.le (dvd_of_map_dvd (S.d n).σ (by rw [← c2, ← curve_point_vanishing_of_fiber_hypotheses]; exact c1))
    rw [S.shifted_index_eq_add, S.shifted_index_eq_add] at this
    omega
  · filter_upwards [S.eval_coordinate_substitution_2 hz, S.eventually_valuation_eq_one (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end AlgebraicCoordinates_1.admissible_local_sections
