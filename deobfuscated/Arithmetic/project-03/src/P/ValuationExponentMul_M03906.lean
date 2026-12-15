module
public import P.ValuationAlgebraMapLeOne_M01156

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem mem_divisor_space_iff {D : Isr_100 k F} {f : F} : f ∈ galois_double_theta_translate D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [Mie_100 k F] in
theorem mem_divisor_space_iff_2 {D : Isr_100 k F} {f : F} (hf : f ≠ 0) : f ∈ galois_double_theta_translate D ↔ ∀ P, -D P ≤ P.valuation_pow_degree_le_of_total_degree_le f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem theta_translate_mono {D E : Isr_100 k F} (h : D ≤ E) : galois_double_theta_translate D ≤ galois_double_theta_translate E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [Mie_100 k F] in
theorem mul_mem_divisor_space_add {D E : Isr_100 k F} {f g : F} (hf : f ∈ galois_double_theta_translate D) (hg : g ∈ galois_double_theta_translate E) :
    f * g ∈ galois_double_theta_translate (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent (P : PadicComplexValuation k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.valuation_pow_degree_le_of_total_degree_le f) := by
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.valuation_exponent_mul (P : PadicComplexValuation k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (f * g) = P.valuation_pow_degree_le_of_total_degree_le f + P.valuation_pow_degree_le_of_total_degree_le g := by
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.valuation_exponent_zpow_1 (P : PadicComplexValuation k F) (f : F) (n : ℤ) : P.valuation_pow_degree_le_of_total_degree_le (f ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le f := by
  rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_zpow₀, WithZero.log_zpow, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.order_constant_eq_zero (P : PadicComplexValuation k F) (a : k) : P.valuation_pow_degree_le_of_total_degree_le (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, P.2.2 a h]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.valuation_exponent_nonneg (P : PadicComplexValuation k F) (f : F) : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  · rw [P.valuation_eq_exp_neg_valuation_exponent h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.valuation_factor_pos_of_finite (P : PadicComplexValuation k F) {f : F} (hf : f ≠ 0) : 0 < P.valuation_pow_degree_le_of_total_degree_le f ↔ P.1 f < 1 := by
  rw [P.valuation_eq_exp_neg_valuation_exponent hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.uniformizer_spec (P : PadicComplexValuation k F) : P.1 P.u = WithZero.exp (-1) ∧ P.valuation_pow_degree_le_of_total_degree_le P.u = 1 ∧ P.u ≠ 0 := ⟨uniformizer_valuation_1 P, by rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, uniformizer_valuation_1, WithZero.log_exp, neg_neg], parameter_ne_zero_1 P⟩

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.eq_of_valuation_ring_subset {P Q : PadicComplexValuation k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := valuation_eq_of_unit_ball_subset h

omit [Mie_100 k F] in
theorem transcendental_iff_not_mem_range {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => transcendental_of_not_mem_range fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem finite_dimensional_adjoin_transcendental {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := finite_dimensional_of_transcendental ht

theorem exists_minimal_prime_separators : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := exists_separating_parameter

theorem separable_of_uniformizer (P : PadicComplexValuation k F) {t : F} (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at ht
  refine separable_of_no_proper_power (transcendental_of_valuation_ne_one P t0 ((P.valuation_factor_pos_of_finite t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, PadicComplexValuation.valuation_exponent_zpow_1] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem PadicComplexValuation.from_spec_eval_of_is_affine_open (P : PadicComplexValuation k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [PadicComplexValuation.ev, dif_pos (exists_residue_representative P hf)]
  exact (exists_residue_representative P hf).choose_spec

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.eval_eq_quadratic_remainder (P : PadicComplexValuation k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [PadicComplexValuation.ev, dif_pos ⟨a, ha⟩]
  exact constant_eq_of_valuation_sub_lt_one P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [Mie_100 k F] in
theorem PadicComplexValuation.eval_eq_zero_of_one_lt (P : PadicComplexValuation k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (valuation_le_one_of_close_constant P h)

theorem PadicComplexValuation.ev_eq_zero_iff_valuation_lt_one (P : PadicComplexValuation k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.from_spec_eval_of_is_affine_open hf, fun e => P.eval_eq_quadratic_remainder (by simpa using e)⟩

theorem PadicComplexValuation.ev_add (P : PadicComplexValuation k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.eval_eq_quadratic_remainder (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (PadicComplexValuation.from_spec_eval_of_is_affine_open P hf) (PadicComplexValuation.from_spec_eval_of_is_affine_open P hg))

theorem PadicComplexValuation.ev_mul_congr (P : PadicComplexValuation k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.eval_eq_quadratic_remainder (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (PadicComplexValuation.from_spec_eval_of_is_affine_open P hf)
  · exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)).trans_lt (PadicComplexValuation.from_spec_eval_of_is_affine_open P hg))

theorem PadicComplexValuation.map_ev (P : PadicComplexValuation k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.eval_eq_quadratic_remainder (by simp)
     map_zero' := P.eval_eq_quadratic_remainder (by simp)
     map_mul' f g := P.ev_mul_congr f.2 g.2
     map_add' f g := P.ev_add f.2 g.2 }, fun _ => rfl⟩

theorem PadicComplexValuation.valuation_aeval_le_one_and_ev (P : PadicComplexValuation k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨valuation_algebra_map_le_one_3 P a, P.eval_eq_quadratic_remainder (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [PadicComplexValuation.ev_add P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [PadicComplexValuation.ev_mul_congr P hp.1 (hf i), hp.2]⟩

theorem exists_coefficient_list (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : PadicComplexValuation k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := exists_minimal_prime_separators (k := k) (F := F)
  have := finite_dimensional_of_transcendental ht
  suffices ∃ P : PadicComplexValuation k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact exists_place_of_valuation_subring ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := finite_dimensional_of_transcendental ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact exists_place_of_valuation_subring ht' O hO hk h

theorem exists_valuation_centered_at_ideal (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : PadicComplexValuation k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := exists_coefficient_list (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem specialization_comparison {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : PadicComplexValuation k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := exists_valuation_centered_at_ideal (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance infinite_padic_complex_valuation : Infinite (PadicComplexValuation k F) := by
  obtain ⟨t, ht, -⟩ := Mie_100.ex (k := k) (F := F)
  choose P hP using specialization_comparison ht
  exact Infinite.of_injective P fun a b e => constant_eq_of_valuation_sub_lt_one (P b) (e ▸ hP a) (hP b)

theorem lead (D : Isr_100 k F) (P : PadicComplexValuation k F) : ∃ l : galois_double_theta_translate D →ₗ[k] k,
    (∀ f : galois_double_theta_translate D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : galois_double_theta_translate D, l f = 0 ↔ (f : F) ∈ galois_double_theta_translate (D - field_range_le_of_ratios_generate P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, uniformizer_valuation_1 P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have transfer_of_algebraic_independent_images : ∀ f : galois_double_theta_translate D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact mem_divisor_space_iff.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, PadicComplexValuation.ev_add P (transfer_of_algebraic_independent_images f) (transfer_of_algebraic_independent_images g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, PadicComplexValuation.ev_mul_congr P (valuation_algebra_map_le_one_3 P a) (transfer_of_algebraic_independent_images f),
        P.eval_eq_quadratic_remainder (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (PadicComplexValuation.ev_eq_zero_iff_valuation_lt_one P (transfer_of_algebraic_independent_images f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, mem_divisor_space_iff]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | wed_100
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne wed_100] using mem_divisor_space_iff.1 f.2 v

omit [IsAlgClosed k] [Mie_100 k F] in
theorem approx (S : Finset (PadicComplexValuation k F)) (a : PadicComplexValuation k F → F) (n : PadicComplexValuation k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := exists_exact_valuation_approximation S a n

theorem integral_of_valuation_bounds (A : Subalgebra k F) {f : F}
    (h : ∀ P : PadicComplexValuation k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := exists_coefficient_list (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end has_bounded_polynomial_representation.V

end
