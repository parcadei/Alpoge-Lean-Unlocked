import P.Bounded_M84505

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing WithZero
open scoped Classical
namespace ValuationLattices

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [Mie_100 k F]

theorem binary_map_height_bound (h : NormalizedMomentBounds) (D : Isr_100 k F) (A : Finset (PadicComplexValuation k F)) (τ : PadicComplexValuation k F → F) (w : PadicComplexValuation k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ galois_double_theta_translate D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, field_range_le_of_ratios_generate Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, field_range_le_of_ratios_generate Q) P) := e P
  have q : (D - ∑ Q ∈ A, field_range_le_of_ratios_generate Q : Isr_100 k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem monodromy_comparison_coefficient (h : NormalizedMomentBounds) {D : Isr_100 k F} (g : (prime_matrix_condition_of_siegel_geometry k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + exists_monic_division_degree_bound k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, frame_residual⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := galois_double_theta_translate D) fun z => by
    rw [lie_residual_commutes, z, finrank_bot] at e
    omega
  refine ⟨y, frame_residual, ?_⟩
  have p := (mem_divisor_space_iff_1 frame_residual).1 hy
  have q : (exists_monic_division_degree_bound k y + D).degree = 0 := by rw [map_add, total_degree_pderiv_le_4, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem mul_mem_divisor_space_add {D : Isr_100 k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ galois_double_theta_translate (D + exists_monic_division_degree_bound k s)) : x * s ∈ galois_double_theta_translate D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [mem_divisor_space_iff_1 (mul_ne_zero x0 s0), deriv_mul_eventually x0 s0, add_assoc, add_comm _ D]
    exact (mem_divisor_space_iff_1 x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}

theorem column_weight_eq_exp (c : ResidueDerivationData_1 W f) (b : PolynomialIdentityWitness L W) (a : b.1 ∈ exists_bounded_irreducible_cover W f) :
    b.2.1 (b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.valuation_eq_exp_neg_valuation_exponent (b.1.residue_ne_zero_iff_valuation_eq_one.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L]

theorem analytic_interpolation_of_height_bound (h : MatrixSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W))
    (w : Subring L → ResidueField W) {V : ValuationExtensionWithFrame L W} (hV : V ∈ exists_bounded_irreducible_cover W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ galois_double_theta_translate (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f)) - algebraMap _ _ (w (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, wed_100, -⟩ := h.basic K L W hW
  have := (wed_100 V).1
  have inj : Function.Injective fun p : PadicComplexValuation (ResidueField W) V.extended_coordinate_values => (⟨V, p⟩ : PolynomialIdentityWitness L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := binary_map_height_bound h.exists_nonsingular_derivative_matrix (c.E V) (N.preimage _ inj.injOn) (fun p => V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f)))
    (fun p => w (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f)) (fun p => column_weight_eq_exp c ⟨V, p⟩ hV) (by unfold ValuationExtensionWithFrame.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem residue_derivation_span_bound (h : MatrixSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q) (c : ResidueDerivationData_1 W f)
    (w : Subring L → ResidueField W) {y : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values} (hy : ∀ V ∈ exists_bounded_irreducible_cover W f, y V ∈ galois_double_theta_translate (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) = w (b.exists_column_choice_for_det_product f)) : c.extension_values_compatible y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem fil_101 (h : MatrixSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q) (c : ResidueDerivationData_1 W f) {b : PolynomialIdentityWitness L W}
    (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (d : ∀ V ∈ exists_bounded_irreducible_cover W f, V ≠ b.1 → 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.filtration_data_of_injective_cast b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ galois_double_theta_translate c.D, (∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V) ∧ b.2.1 (b.1.dist_le_of_rare_residue_error z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ exists_bounded_irreducible_cover W f) => analytic_interpolation_of_height_bound h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold TranscendentalPlaceData.filtration_data_of_injective_cast at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (residue_derivation_span_bound h hW ν c 1 hy fun a n => a.2.eval_eq_quadratic_remainder (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, column_weight_eq_exp c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : MatrixSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q) (c : ResidueDerivationData_1 W f) {V₀ : ValuationExtensionWithFrame L W}
    (h₀ : V₀ ∈ exists_bounded_irreducible_cover W f) (d : ∀ V ∈ exists_bounded_irreducible_cover W f, V ≠ V₀ → 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.exists_column_choice_for_det_product f = a'.exists_column_choice_for_det_product f → a = a') :
    ∃ z ∈ galois_double_theta_translate c.D, (∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V) ∧ V₀.dist_le_of_rare_residue_error z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.exists_column_choice_for_det_product f = O →
      a.2.ev (1 / a.1.dist_le_of_rare_residue_error (c.t (a.exists_column_choice_for_det_product f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.exists_column_choice_for_det_product f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ exists_bounded_irreducible_cover W f) (q : V ≠ V₀) => analytic_interpolation_of_height_bound h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (residue_derivation_span_bound h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ mem_divisor_space_iff.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.eval_eq_quadratic_remainder (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem semilinear_degree_transfer (h : MatrixSpanBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : ResidueDerivationData_1 W f) {s : L}
    (u : ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation s = 1) :
    ∃ c' : ResidueDerivationData_1 W f, c'.D = c.D + exists_monic_division_degree_bound K s ∧ ∀ V, c'.E V = c.E V + exists_monic_division_degree_bound _ (V.dist_le_of_rare_residue_error s) := by
  obtain ⟨_, _, wed_100, -⟩ := h.basic K L W hW
  obtain ⟨c', -, lie_derivation_defects, odd_box_size_mul_square⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -exists_monic_division_degree_bound K s, fun V => -exists_monic_division_degree_bound _ (V.dist_le_of_rare_residue_error s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, local_order_eq_valuation_exponent], fun a n => by
      have := (wed_100 a.1).1
      rw [Finsupp.neg_apply, local_order_eq_valuation_exponent]⟩ (-1)
  exact ⟨c', by rw [lie_derivation_defects, neg_one_zsmul, neg_neg], fun V => by rw [odd_box_size_mul_square, neg_one_zsmul, neg_neg]⟩

end ValuationLattices
open ValuationLattices

theorem independent_triple_of_base_condition (h : MatrixSpanBounds) : FiniteSpanBounds.IndependentTriple := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact fil_101 h hW ν c hb d d'
  obtain ⟨_, _, wed_100, -⟩ := h.basic K L W hW
  have : ∀ V : ValuationExtensionWithFrame L W, ∃ y : V.extended_coordinate_values, y ≠ 0 ∧ (V = b.1 → c.E V + exists_monic_division_degree_bound _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (wed_100 b.1).1
      exact (monodromy_comparison_coefficient h.exists_nonsingular_derivative_matrix g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y frame_residual hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation s = 1 := fun V a => V.residue_ne_zero_iff_valuation_eq_one.1 ((hs V a).2.trans_ne (frame_residual V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', lie_derivation_defects, odd_box_size_mul_square⟩ := semilinear_degree_transfer h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := ValuationLattices.trivial h hW ν c' hb (fun V a q => by
    have := (wed_100 V).1
    rw [odd_box_size_mul_square, map_add, total_degree_pderiv_le_4, add_zero]; exact d V a q) g (by rw [odd_box_size_mul_square, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ galois_double_theta_translate c.D := ValuationLattices.mul_mem_divisor_space_add s0 (theta_translate_mono lie_derivation_defects.le hx)
  have r₁ : ∀ V ∈ exists_bounded_irreducible_cover W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (wed_100 b.1).1
  rw [b.1.reduce_prime_pow_mul (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.valuation_eq_exp_neg_valuation_exponent (frame_residual _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, local_order_eq_valuation_exponent]

end w_arith.UniformTestBounds.FiniteSpanBounds
