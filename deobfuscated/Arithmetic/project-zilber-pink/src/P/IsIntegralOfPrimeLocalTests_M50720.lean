import P.WeightedIrreducibilityBounds_M22481
import P.ExistsSimultaneousValuationWitness_M65830
import P.ValuationBoundOfFourTermRelation_M18263

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialMethods.analytic_descent_1
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H finite_scale_index.H.ValuedFieldIntegration
open PolynomialMatrix_4 hiding closed_projective_embedding_mono
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100 rational_polynomial_eval rational_eval_eq_aeval rational_eval_mem

theorem bound_add_five {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (definable_coordinate_bounds a) :=
  (Le.pow (j := j + 3) ((h.add (Le.bounded_projection_nat_cast (a := 2) (by decide))).mono (by omega)) (Le.bounded_projection_nat_cast (a := 3) (by decide))).hei_100 (by
    unfold definable_coordinate_bounds; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem map_bilinear_expression {X a : ℕ} (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (h : Le 99 X a := by
    repeat' first
      | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by assumption) | exact PolynomialMatrix_4.Le.bounded_projection_nat_cast (by decide)
      | with_reducible apply PolynomialMethods.analytic_descent_1.bound_add_five | with_reducible apply PolynomialMatrix_4.Le.pow | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.add | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by omega)) : a ≤ E 1 X :=
  valuation_comparison_of_relations hX h
theorem complex_linear_part_basis : matrix_bound_le_polynomial_bound := fun j R _ h => (iterate_le_ackermann_2 (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((iterate_le_ackermann_2 (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem le_expanded_bound_of_level_le (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem iterate_bound_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem assemble_block_matrix {X : ℕ} (h : PolynomialMatrix_4.ContainsSpecialLinear_1 X) : 9 ≤ X := le_trans (by norm_num) h

def PadicComplexValuation (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ period_lattice c f
namespace PadicComplexValuation
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : PadicComplexValuation 0 X fun _ => a := ⟨a, .measure_singleton_eq_zero h, .const a⟩
theorem analytic_at_matrix_of : PadicComplexValuation 0 X fun P => P := ⟨1, .exists_exponential_counting_parameters, .analytic_at_matrix_of⟩
theorem mul (h : PadicComplexValuation j X f) (h' : PadicComplexValuation j' X f') : PadicComplexValuation (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : PadicComplexValuation j X f) (h' : PadicComplexValuation j' X f') : PadicComplexValuation (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .exists_exponential_counting_parameters, b.add d⟩
theorem pow (h : PadicComplexValuation j X f) (n : ℕ) (l : n ≤ X := by omega) : PadicComplexValuation (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.measure_singleton_eq_zero l), b.pow n⟩
theorem definable_coordinate_bounds (h : PadicComplexValuation j X f) : PadicComplexValuation (j + 2) X fun P => IntegralSpecialization_1.definable_coordinate_bounds (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.bounded_projection_nat_cast (a := 2) (by decide))).add .exists_exponential_counting_parameters).mul (.bounded_projection_nat_cast (a := 3) (by decide)), fun P l => le_trans
    (by unfold IntegralSpecialization_1.definable_coordinate_bounds; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : PadicComplexValuation j X f) (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (valuation_comparison_of_relations hX (a.mono l)))
end PadicComplexValuation

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem zero_free_polydisc_zero : IntegralSpecialization_1.ZeroFreePolydisc (0 : MvPolynomial σ ℤ) Y := by simpa using zero_free_polydisc_nat_cast (τ := σ) (Nat.zero_le _)
theorem zero_free_polydisc_one : IntegralSpecialization_1.ZeroFreePolydisc (1 : MvPolynomial σ ℤ) Y := by simpa using zero_free_polydisc_nat_cast (τ := σ) (n := 1) Nat.one_le_two_pow
theorem zero_free_of_affine_coefficients {c : ℤ} (h : c.natAbs ≤ Y) : IntegralSpecialization_1.ZeroFreePolydisc (C c : MvPolynomial σ ℤ) Y := (ClosedProjectiveEmbedding.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem monomial_sum_bound {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, IntegralSpecialization_1.ZeroFreePolydisc (f i) Y) (c : s.card ≤ 2 ^ X) :
    IntegralSpecialization_1.ZeroFreePolydisc (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (nat_cast_le_two_pow c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem polynomial_bounds_prod {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, IntegralSpecialization_1.ZeroFreePolydisc (f i) Y) :
    IntegralSpecialization_1.ZeroFreePolydisc (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_free_polydisc_one (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact zero_free_polydisc_mul_1 (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem zero_free_polydisc_rename_2 (e : σ → τ) (h : IntegralSpecialization_1.ZeroFreePolydisc f Y) : IntegralSpecialization_1.ZeroFreePolydisc (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem weighted_bounds_mul {p q : Polynomial (MvPolynomial σ ℤ)} (h : polynomial_valuation_bound_3 p X) (h' : polynomial_valuation_bound_3 q Y) : polynomial_valuation_bound_3 (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact zero_free_polydisc_zero
  · rw [Polynomial.coeff_mul, two_mul]
    exact monomial_sum_bound (fun i _ => zero_free_polydisc_mul_1 (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem WeightedIrreducibilityBounds.mono (h : WeightedIrreducibilityBounds T a X) (l : X ≤ Y) : WeightedIrreducibilityBounds T a Y := h.imp fun _ h => ⟨polynomial_valuation_bound_mono h.1 l, h.2⟩
theorem WeightedIrreducibilityBounds.up (h : WeightedIrreducibilityBounds T a X) (k : ℕ) : WeightedIrreducibilityBounds T a (E k X) := h.mono (le_expansion k X)
theorem WeightedIrreducibilityBounds.mem_of_automorphic_norm_identity (h : WeightedIrreducibilityBounds T a X) : a ∈ mem_valuation_subring_of_over T := let ⟨p, u, e⟩ := h; mem_iff_is_integral.2 ⟨p, u.1, e⟩
theorem mem_ideal_span_iff_polynomial_lift (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (h : IntegralSpecialization_1.ZeroFreePolydisc f X) : WeightedIrreducibilityBounds T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := assemble_block_matrix hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using zero_free_polydisc_one (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using zero_free_polydisc_zero (σ := σ) (Y := X)⟩, by simp [eval_int_mv_polynomial]⟩
theorem weighted_irreducibility_at_coordinate (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) (i : σ) : WeightedIrreducibilityBounds T (T i) X := by
  simpa using mem_ideal_span_iff_polynomial_lift (T := T) hX (closed_projective_embedding_mono (zero_free_polydisc_variable i) (by have := assemble_block_matrix hX; omega))
theorem weighted_irreducibility_zero (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) : WeightedIrreducibilityBounds T 0 X := by simpa using mem_ideal_span_iff_polynomial_lift (T := T) hX zero_free_polydisc_zero
theorem weighted_irreducibility_of_special_linear (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) {n : ℕ} (h : n ≤ X) : WeightedIrreducibilityBounds T n X := by simpa using mem_ideal_span_iff_polynomial_lift (T := T) hX (zero_free_of_affine_coefficients (c := n) h)
theorem WeightedIrreducibilityBounds.exists_polynomial_lift_with_support {T' : τ → L} (h : WeightedIrreducibilityBounds T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : WeightedIrreducibilityBounds T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact zero_free_polydisc_rename_2 e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_int_mv_polynomial, r]
theorem lead (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, IntegralSpecialization_1.ZeroFreePolydisc (q.coeff k) X)
    (e : q.eval₂ (eval_int_mv_polynomial T) a = 0) : WeightedIrreducibilityBounds T (eval_int_mv_polynomial T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact weighted_irreducibility_zero (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (le_expansion 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [zero_free_polydisc_one, closed_projective_embedding_mono (zero_free_polydisc_mul_1 (h k) (zero_free_polydisc_pow (h _) _)) (map_bilinear_expression hX)]
theorem polynomial_relation_of_integral {p : Polynomial (MvPolynomial σ ℤ)} (h : polynomial_valuation_bound_3 p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (eval_int_mv_polynomial T) b = 0 := by
  classical
  exact ⟨(p.map (eval_int_mv_polynomial T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem exists_bounded_monic_vanishing_polynomial (s : Finset L) (h : ∀ a ∈ s, WeightedIrreducibilityBounds T a X) : ∃ p, polynomial_valuation_bound_3 p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (eval_int_mv_polynomial T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [zero_free_polydisc_one, zero_free_polydisc_zero]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, polynomial_valuation_bound_mono (weighted_bounds_mul u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem exists_lift_of_monic_root {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : divisor_section_space_1 x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ divisor_section_space_1 x)
    {p : Polynomial (MvPolynomial τ ℤ)} (local_congruence_of_intertwining : p.Monic) (e : p.eval₂ (eval_int_mv_polynomial fun i => val φ (w i)) a = 0) :
    ∃ b ∈ divisor_section_space_1 x, p.eval₂ (eval_int_mv_polynomial w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (ApproximateDerivation_1.lie_residual_commutes σ K x hx L).2 φ (p.map (eval_int_mv_polynomial w)) a (local_congruence_of_intertwining.map _) (witt_lift_coeff_sum _ hw p) (Eq.trans (by
    rw [local_congruence_of_intertwining.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (place_aeval φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem analytic_bound_of_valuation_estimates (hT : IsTranscendenceBasis ℚ T) (h : BoundedAlgebraicInteger T a Y) (d : finrank_adjoin_le_card_of_galois_labels T a ≤ Y) : WeightedIrreducibilityBounds T a ((Y + 1) * Y) := by
  obtain ⟨p, local_congruence_of_intertwining, n, e, c⟩ := box_parametrization_principle.binary_cubic_covariant_holds σ L T hT a h.1
  exact ⟨p, ⟨local_congruence_of_intertwining, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (one_le_two_pow_1 _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact effective_bound_of_prime_power_window (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem scale_dominates_trace_sum_mul : complexity_derivative_condition := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c h_loc_2383 hν hw ⟨q, hq, e⟩
  replace hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := derivation_submodule_transfer ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (ApproximateDerivation_1.lie_residual_commutes σ K x hx L).1 T
  choose p hp f670928 using hw
  choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun i => exists_lift_of_monic_root hx φ (coordinate_mem_generated x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact f670928 i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_loc_2383.ne')
  have exists_homogeneous_auxiliary_family : ∀ i, u i / ν ∈ divisor_section_space_1 x := fun i => mem_section_of_nat_mul_mem h_loc_2383 (by rw [nu]; exact u1 i)
  obtain ⟨b, evr_100, blm_100, def_100⟩ := exists_lift_of_monic_root hx φ exists_homogeneous_auxiliary_family hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 h_loc_2383.ne') (by
      rw [← triple_sub_one_mul_eq_zero i, ← val_nat_cast φ, ← residue_congr_mul φ (natCast_mem _ _) (exists_homogeneous_auxiliary_family i), nu])])
  have z := bounded_algebraic_integer_of_scaled_root hx (polynomial_valuation_bound_mono hq (le_coordinate_estimate X)) h_loc_2383 ((hν.trans (le_coordinate_estimate X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using bounded_algebraic_integer_of_scaled_root hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (SiegelGeometry.scalar_extension_condition_1.finite_place_sum.exists_complex_lattice_realization i).mono (show 1 ≤ X by omega) (one_le_two_pow_1 X)) (mem_subfield_of_algebraic_sequence i)) blm_100
  choose S s1 s2 using fun i => polynomial_relation_of_integral (hp i) x
  obtain ⟨R, r1, r2⟩ := mem_of_iterate_smul_relation (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.map_eval_int_polynomial (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [mem_subfield_of_algebraic_sequence, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, mem_matrix_submodule x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (finrank_le_card_of_conjugates hx (a := ν ^ definable_coordinate_bounds X * b) (R := R.image (ν ^ definable_coordinate_bounds X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b blm_100, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (analytic_bound_of_valuation_estimates hx (bounded_algebraic_integer_mono z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (map_bilinear_expression hX)
  have := PolynomialValuations.eval_residue_eq_zero φ (coordinate_mem_generated x) (mem_field_of_mem_valuation_set z.1) p2
  rw [_root_.funext hφ, residue_congr_mul φ (pow_mem (natCast_mem _ _) _) evr_100, valuation_bound_of_curve_expansion φ (natCast_mem _ _), val_nat_cast, def_100] at this
  exact ⟨P, p1, this⟩
section
variable (hX : PolynomialMatrix_4.ContainsSpecialLinear_1 X)
include hX
theorem WeightedIrreducibilityBounds.trdeg_of_independent_coordinate_polynomials [Fintype τ] {w : τ → L} (h : WeightedIrreducibilityBounds w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, WeightedIrreducibilityBounds T (w i) X) : WeightedIrreducibilityBounds T a (E 1 X) := by
  simpa using scale_dominates_trace_sum_mul σ τ L T w a X 1 hX c one_pos (by have := assemble_block_matrix hX; omega) (by simpa using hw) h
theorem exists_rescaled_parameter_bounds (h : WeightedIrreducibilityBounds T a X) (h' : WeightedIrreducibilityBounds T b X) {f : MvPolynomial Bool ℤ} (p : IntegralSpecialization_1.ZeroFreePolydisc f X) : WeightedIrreducibilityBounds T (aeval (cond · a b) f) (E 1 X) :=
  (mem_ideal_span_iff_polynomial_lift hX p).trdeg_of_independent_coordinate_polynomials hX (by have := assemble_block_matrix hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem WeightedIrreducibilityBounds.mul (h : WeightedIrreducibilityBounds T a X) (h' : WeightedIrreducibilityBounds T b X) : WeightedIrreducibilityBounds T (a * b) (E 1 X) := by
  simpa using exists_rescaled_parameter_bounds hX h h' (closed_projective_embedding_mono (zero_free_polydisc_mul_1 (zero_free_polydisc_variable true) (zero_free_polydisc_variable false)) (by have := assemble_block_matrix hX; omega))
theorem WeightedIrreducibilityBounds.fg_adjoin_and_is_transcendence_basis (h : WeightedIrreducibilityBounds T a X) (h' : WeightedIrreducibilityBounds T b X) : WeightedIrreducibilityBounds T (a - b) (E 1 X) := by
  simpa using exists_rescaled_parameter_bounds hX h h' (closed_projective_embedding_mono (zero_free_polydisc_sub (zero_free_polydisc_variable true) (zero_free_polydisc_variable false)) (by have := assemble_block_matrix hX; omega))
theorem WeightedIrreducibilityBounds.polynomial_expression_bound_map_of_monomials (h : WeightedIrreducibilityBounds T a X) (h' : WeightedIrreducibilityBounds T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : WeightedIrreducibilityBounds T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using exists_rescaled_parameter_bounds (hX.E 1) (h.up 1) (h'.up 1) (closed_projective_embedding_mono (zero_free_polydisc_sub (zero_free_polydisc_mul_1 (zero_free_of_affine_coefficients u) (zero_free_polydisc_variable true)) (zero_free_polydisc_mul_1 (zero_free_of_affine_coefficients v) (zero_free_polydisc_variable false))) (map_bilinear_expression hX))
theorem galois_prime_set_estimate (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, WeightedIrreducibilityBounds T a X) :
    ∃ F, F ≠ 0 ∧ IntegralSpecialization_1.ZeroFreePolydisc F (E 1 X) ∧ ∀ a ∈ s, WeightedIrreducibilityBounds T (eval_int_mv_polynomial T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F fixed_subfield constraint_indicator_product joint_observable_filtration using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ IntegralSpecialization_1.ZeroFreePolydisc F X ∧ WeightedIrreducibilityBounds T (eval_int_mv_polynomial T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, zero_free_polydisc_one, by rw [div_zero]; exact weighted_irreducibility_zero (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, IntegralSpecialization_1.ZeroFreePolydisc (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 fixed_subfield, closed_projective_embedding_mono (polynomial_bounds_prod s constraint_indicator_product) (map_bilinear_expression hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (joint_observable_filtration a m).mul (hX.E 1) (mem_ideal_span_iff_polynomial_lift (hX.E 1) (closed_projective_embedding_mono (polynomial_bounds_prod _ fun b n => constraint_indicator_product b (Finset.mem_of_mem_erase n)) (map_bilinear_expression hX)))
theorem exists_bounded_common_annihilator {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, WeightedIrreducibilityBounds T (a i) X) :
    ∃ p, polynomial_valuation_bound_3 p (E 1 X) ∧ ∀ i, p.eval₂ (eval_int_mv_polynomial T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := exists_bounded_monic_vanishing_polynomial (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, polynomial_valuation_bound_mono u (map_bilinear_expression hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem isi_100 : matrix_descent_1 := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(exists_bounded_monic_vanishing_polynomial s h).imp fun _ u => ⟨polynomial_valuation_bound_mono u.1 (map_bilinear_expression hX), u.2⟩, galois_prime_set_estimate hX s c h⟩⟩

end PolynomialMethods.analytic_descent_1
