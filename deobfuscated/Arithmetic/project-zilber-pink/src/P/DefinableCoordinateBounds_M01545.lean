import P.BinaryPolynomial_M45247
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
open MvPolynomial

def Int_100 (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace Int_100
variable {f f' : ℕ → ℕ}
theorem const (a : ℕ) : Int_100 fun _ => a :=
  ⟨a, fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)⟩
theorem analytic_at_matrix_of : Int_100 fun X => X := ⟨1, fun X _ => by simp⟩
theorem mul (h : Int_100 f) (h' : Int_100 f') : Int_100 fun X => f X * f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun X hX => by rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)⟩
theorem add (h : Int_100 f) (h' : Int_100 f') : Int_100 fun X => f X + f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun X hX => ?_⟩
  have a : f X ≤ X ^ (c + c') := (h X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : f' X ≤ X ^ (c + c') := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := Nat.mul_le_mul_left (X ^ (c + c')) hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
end Int_100

abbrev ZeroFreePolydisc {τ : Type} (f : MvPolynomial τ ℤ) (Y : ℕ) : Prop := ClosedProjectiveEmbedding f Y (2 ^ Y)
abbrev BoundedAlgebraicInteger {σ L : Type} [Field L] (T : σ → L) (a : L) (Y : ℕ) : Prop := finite_place_sum T a Y (2 ^ Y)
theorem effective_bound_of_prime_power_window {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h
theorem one_le_two_pow_1 (a : ℕ) : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
theorem nat_cast_le_two_pow {n a : ℕ} (h : n ≤ 2 ^ a) : (n : ℝ) ≤ 2 ^ a := by exact_mod_cast h

section
variable {τ : Type} {f f' : MvPolynomial τ ℤ} {Y Y' : ℕ}
theorem closed_projective_embedding_mono (h : ZeroFreePolydisc f Y) (hY : Y ≤ Y') : ZeroFreePolydisc f Y' := h.mono hY (effective_bound_of_prime_power_window hY)
theorem zero_free_polydisc_mul_1 (h : ZeroFreePolydisc f Y) (h' : ZeroFreePolydisc f' Y') : ZeroFreePolydisc (f * f') (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem zero_free_polydisc_sub (h : ZeroFreePolydisc f Y) (h' : ZeroFreePolydisc f' Y) : ZeroFreePolydisc (f - f') (Y + 1) :=
  (h.fg_adjoin_and_is_transcendence_basis h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem zero_free_polydisc_nat_cast {n : ℕ} (h : n ≤ 2 ^ Y) : ZeroFreePolydisc (C (n : ℤ) : MvPolynomial τ ℤ) Y :=
  (ClosedProjectiveEmbedding.C (n : ℤ)).mono (Nat.zero_le Y) (by simpa using nat_cast_le_two_pow h)
theorem zero_free_polydisc_variable (i : τ) : ZeroFreePolydisc (X i : MvPolynomial τ ℤ) 1 := (ClosedProjectiveEmbedding.X i).mono le_rfl (by norm_num)
theorem zero_free_polydisc_pow (h : ZeroFreePolydisc f Y) (n : ℕ) : ZeroFreePolydisc (f ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem zero_free_polydisc_aeval {τ' : Type} {x : τ → MvPolynomial τ' ℤ} (h : ZeroFreePolydisc f Y) (hx : ∀ i, ZeroFreePolydisc (x i) Y') :
    ZeroFreePolydisc (aeval x f) (Y + Y' * Y) :=
  (h.comp (one_le_two_pow_1 Y') hx).mono (Nat.le_add_left _ _) (by rw [← pow_mul, ← pow_add])
theorem nat_abs_le_of_constant_bound {n : ℤ} (h : ZeroFreePolydisc (C n : MvPolynomial τ ℤ) Y) : n.natAbs ≤ 2 ^ Y := by
  have := h 0 1 le_rfl (by simp)
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, one_pow, mul_one] at this
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this
theorem bounded_linear_binomial {a b : ℕ} (ha : a ≤ 2 ^ Y) (hb : b ≤ 2 ^ Y) (i j : τ) :
    ZeroFreePolydisc (C (a : ℤ) * X i - C (b : ℤ) * X j : MvPolynomial τ ℤ) (Y + 1 + 1) :=
  zero_free_polydisc_sub (zero_free_polydisc_mul_1 (zero_free_polydisc_nat_cast ha) (zero_free_polydisc_variable i)) (zero_free_polydisc_mul_1 (zero_free_polydisc_nat_cast hb) (zero_free_polydisc_variable j))
theorem indep_mono {F : Type} [Field F] {t : τ → F} (h : Indep t Y') (hY : Y ≤ Y') : Indep t Y :=
  fun f hf => h f (closed_projective_embedding_mono hf hY)
end

section
variable {σ L : Type} [Field L] {T : σ → L} {a b : L} {Y Y' : ℕ}
theorem bounded_algebraic_integer_mono (h : BoundedAlgebraicInteger T a Y) (hY : Y ≤ Y') : BoundedAlgebraicInteger T a Y' := h.mono hY (effective_bound_of_prime_power_window hY)
theorem bounded_algebraic_integer_mul (h : BoundedAlgebraicInteger T a Y) (h' : BoundedAlgebraicInteger T b Y') : BoundedAlgebraicInteger T (a * b) (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem bounded_algebraic_integer_add (h : BoundedAlgebraicInteger T a Y) (h' : BoundedAlgebraicInteger T b Y) : BoundedAlgebraicInteger T (a + b) (Y + 1) :=
  (h.add h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem bounded_algebraic_integer_nat {n : ℕ} (h : n ≤ 2 ^ Y) : BoundedAlgebraicInteger T (n : L) Y := (finite_place_sum.natCast n).mono (Nat.zero_le Y) (nat_cast_le_two_pow h)
theorem bounded_algebraic_integer_pow (h : BoundedAlgebraicInteger T a Y) (n : ℕ) : BoundedAlgebraicInteger T (a ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem bounded_algebraic_integer_zero : BoundedAlgebraicInteger T 0 Y := by simpa using bounded_algebraic_integer_nat (T := T) (Nat.zero_le (2 ^ Y))
theorem witt_lift_coeff_sum {τ S : Type} [SetLike S L] [SubringClass S L] (A : S) {w : τ → L} (hw : ∀ i, w i ∈ A)
    (q : Polynomial (MvPolynomial τ ℤ)) (k : ℕ) : (q.map (eval_int_mv_polynomial w)).coeff k ∈ A := by
  rw [Polynomial.coeff_map]; exact aeval_mem_of_integral_coeffs A hw _
theorem eval_affine_line_substitution {τ : Type} (w : τ → L) (c : τ → ℕ) (t : L) (f : MvPolynomial τ ℤ) :
    ((aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) f :
      Polynomial (MvPolynomial τ ℤ)).map (eval_int_mv_polynomial w)).eval t = aeval (fun i => w i + c i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; simp
variable [CharZero L]
theorem mem_section_of_nat_mul_mem {n : ℕ} (n0 : 0 < n) (h : (n : L) * a ∈ divisor_section_space_1 T) : a ∈ divisor_section_space_1 T := by
  have := mul_mem (rat_cast_mem T (n : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0.ne')] at this

theorem bounded_algebraic_integer_scaled_eval (h1 : scaled_corrections_mem_valuation_subring) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {w : τ → L} {ν : ℕ} (hf : ZeroFreePolydisc f Y)
    (h_loc_2383 : 0 < ν) (hν : ν ≤ 2 ^ Y) (hw : ∀ i, BoundedAlgebraicInteger T (ν * w i) Y) : BoundedAlgebraicInteger T (ν ^ Y * aeval w f) (2 * Y * Y + Y) := by
  have exists_homogeneous_auxiliary_family : ∀ i, w i ∈ divisor_section_space_1 T := fun i => mem_section_of_nat_mul_mem h_loc_2383 (hw i).matrix_relation_of_mem
  refine ⟨?_, fun φ ρ hρ hT => ?_⟩
  · rw [f.as_sum, map_sum, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    have hd : ∑ i, μ i ≤ Y := by
      have := (le_totalDegree hμ).trans (h1 τ f _ _ hf).1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
    have e : (ν : L) ^ Y * aeval w (monomial μ (f.coeff μ)) =
        ((f.coeff μ : ℤ) : L) * ν ^ r * ∏ i, (ν * w i) ^ μ i := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hr]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, algebraMap_int_eq, eq_intCast]
      ring
    rw [e]
    exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (prod_mem fun i _ => pow_mem (hw i).1 _)
  · have b : ∀ i, ‖val φ (w i)‖ ≤ 2 ^ Y * ρ ^ Y := fun i => by
      have := (hw i).2 φ ρ hρ hT
      rw [residue_congr_mul φ (natCast_mem _ _) (exists_homogeneous_auxiliary_family i), val_nat_cast, norm_mul, Complex.norm_natCast] at this
      exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 h_loc_2383)).trans this
    have c := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_two_pow_1 Y) (one_le_pow₀ hρ)) b
    rw [residue_congr_mul φ (pow_mem (natCast_mem _ _) _) (aeval_mem_of_integral_coeffs _ exists_homogeneous_auxiliary_family f), valuation_bound_of_curve_expansion φ (natCast_mem _ _), val_nat_cast,
      place_aeval φ exists_homogeneous_auxiliary_family, norm_mul, norm_pow, Complex.norm_natCast]
    have d := nat_cast_le_two_pow hν
    calc _ ≤ ((2 : ℝ) ^ Y) ^ Y * (2 ^ Y * (2 ^ Y * ρ ^ Y) ^ Y) := by gcongr
      _ = 2 ^ (2 * Y * Y + Y) * ρ ^ (Y * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by nlinarith)) (by positivity)

def definable_coordinate_bounds (Y : ℕ) : ℕ := 2 * Y * Y + Y + 1 + Y * (Y * Y + Y) + Y

theorem scaled_correction_lift (h1 : scaled_corrections_mem_valuation_subring) (h4 : valuation_absolute_value_bound_2) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {τ : Type} [Fintype τ]
    {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d ν : ℕ} {w : τ → L} {s t : L} (hd : q.natDegree = d) (lift_radius : d ≤ Y)
    (lc : q.coeff d = C N) (is_compatible_lie_extension : N ≠ 0) (hq : ∀ k, ZeroFreePolydisc (q.coeff k) Y) (h_loc_2383 : 0 < ν) (hν : ν ≤ 2 ^ Y)
    (hw : ∀ i, BoundedAlgebraicInteger T (ν * w i) Y) (hs : BoundedAlgebraicInteger T s Y) (s0 : (Polynomial.C s).coeff d = 0)
    (e : (q.map (eval_int_mv_polynomial w)).eval t = s) : BoundedAlgebraicInteger T ((ν ^ Y * N.natAbs : ℕ) * t) (definable_coordinate_bounds Y) := by
  have hN : BoundedAlgebraicInteger T (N : L) Y := (finite_place_sum.power_series_condition_map N).mono (Nat.zero_le Y) (by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast nat_abs_le_of_constant_bound (lc ▸ hq d))
  have hp := bounded_algebraic_integer_pow (bounded_algebraic_integer_nat (T := T) hν) Y
  obtain ⟨p, hp'⟩ : ∃ p, p = Polynomial.C ((ν : L) ^ Y) * (q.map (eval_int_mv_polynomial w) - Polynomial.C s) := ⟨_, rfl⟩
  have co : ∀ k, p.coeff k = ν ^ Y * aeval w (q.coeff k) + -(ν ^ Y * (Polynomial.C s).coeff k) := fun k => by
    rw [hp', Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, eval_int_eq_aeval]; ring
  have cd : p.coeff d = ν ^ Y * N := by rw [co, s0, lc]; simp
  have c0 : p.coeff d ≠ 0 := by
    rw [cd]; exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h_loc_2383.ne')) (Int.cast_ne_zero.2 is_compatible_lie_extension)
  have nd : p.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    rw [hp']
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le) c0
  have ld : p.leadingCoeff = ν ^ Y * N := by rw [Polynomial.leadingCoeff, nd, cd]
  have hc : ∀ k, BoundedAlgebraicInteger T (p.coeff k) (2 * Y * Y + Y + 1) := fun k => by
    rw [co]
    refine bounded_algebraic_integer_add (bounded_algebraic_integer_scaled_eval h1 (hq k) h_loc_2383 hν hw) (bounded_algebraic_integer_mono (bounded_algebraic_integer_mul hp (?_ : BoundedAlgebraicInteger T _ Y)).exi_106 (by nlinarith))
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hs, bounded_algebraic_integer_zero]
  have weighted_vanishing_transfer : p.eval₂ (RingHom.id L) t = 0 := by
    rw [Polynomial.eval₂_id, hp', Polynomial.eval_mul, Polynomial.eval_sub, e, Polynomial.eval_C (a := s), sub_self,
      mul_zero]
  have key := (h4 σ L T hT (ν ^ Y * N * t) (2 * Y * Y + Y + 1 + Y * (Y * Y + Y)) _ (one_le_two_pow_1 _)).2.1
    p.integralNormalization (Polynomial.monic_integralNormalization (by rintro rfl; exact c0 rfl))
    (ld ▸ Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) weighted_vanishing_transfer fun _ h => h) fun k hk => by
      rw [Polynomial.natDegree_integralNormalization] at hk ⊢
      rw [Polynomial.integralNormalization_coeff_ne_natDegree hk.ne, ld]
      exact (bounded_algebraic_integer_mono (bounded_algebraic_integer_mul (hc k) (bounded_algebraic_integer_pow (bounded_algebraic_integer_mul hp hN) _)) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)).mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  have commutator_of_weight_vector : BoundedAlgebraicInteger T (ν ^ Y * N * t) (definable_coordinate_bounds Y) := key.mono (Nat.le_add_right _ _) (by
    rw [Polynomial.natDegree_integralNormalization, nd, definable_coordinate_bounds, pow_add _ _ Y, mul_comm]
    exact mul_le_mul_of_nonneg_left (nat_cast_le_two_pow (lift_radius.trans Nat.lt_two_pow_self.le)) (by positivity))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · simpa using commutator_of_weight_vector
  · simpa using commutator_of_weight_vector.exi_106
end

def FinitelyGeneratedRelAlgClosedBase {L : Type} [Field L] (K E : Set L) (n : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  Fintype.card ι ≤ n ∧ ∀ x ∈ E, ∃ c : ι → L, (∀ i, c i ∈ K) ∧ x = ∑ i, c i * b i
section
variable {L : Type} [Field L]
theorem FinitelyGeneratedRelAlgClosedBase.mono {K K' E E' : Set L} {n n' : ℕ} (h : FinitelyGeneratedRelAlgClosedBase K E n) (hK : K ⊆ K') (hE : E' ⊆ E) (hn : n ≤ n') :
    FinitelyGeneratedRelAlgClosedBase K' E' n' := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  exact ⟨ι, _, b, h1.trans hn, fun x hx => (h2 x (hE hx)).imp fun c hc => ⟨fun i => hK (hc.1 i), hc.2⟩⟩
theorem FinitelyGeneratedRelAlgClosedBase.trans {K E E' : Set L} {n n' : ℕ} (h : FinitelyGeneratedRelAlgClosedBase K E n) (h' : FinitelyGeneratedRelAlgClosedBase E E' n') : FinitelyGeneratedRelAlgClosedBase K E' (n' * n) := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  obtain ⟨ι', _, b', h_loc_21736, h2'⟩ := h'
  refine ⟨ι' × ι, inferInstance, fun p => b p.2 * b' p.1, by rw [Fintype.card_prod]; exact Nat.mul_le_mul h_loc_21736 h1,
    fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h2' x hx
  choose d hd e using fun j => h2 (c j) (hc j)
  refine ⟨fun p => d p.1 p.2, fun p => hd _ _, ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [e j, Finset.sum_mul]; simp only [mul_assoc]
variable {K : Type} [Field K] [Algebra K L]
theorem quotient_coordinate_adjoin (E : IntermediateField K L) [FiniteDimensional K E] :
    FinitelyGeneratedRelAlgClosedBase (Set.range (algebraMap K L)) (E : Set L) (Module.finrank K E) := by
  refine ⟨Fin (Module.finrank K E), inferInstance, fun i => Module.finBasis K E i, by simp, fun x hx =>
    ⟨fun i => algebraMap K L ((Module.finBasis K E).repr ⟨x, hx⟩ i), fun i => ⟨_, rfl⟩, ?_⟩⟩
  have := congrArg E.val ((Module.finBasis K E).sum_repr ⟨x, hx⟩)
  rw [map_sum] at this
  simp only [map_smul] at this
  simp only [Algebra.smul_def] at this
  exact this.symm
theorem algebraic_of_affine_coordinates (E : IntermediateField K L) {n : ℕ} (h : FinitelyGeneratedRelAlgClosedBase (Set.range (algebraMap K L)) (E : Set L) n) :
    FiniteDimensional K E ∧ Module.finrank K E ≤ n := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  have le : Subalgebra.toSubmodule E.toSubalgebra ≤ Submodule.span K (Set.range b) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := h2 x hx
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hc i
    rw [← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := FiniteDimensional.span_of_finite K (Set.finite_range b)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card b).trans h1)⟩
theorem adjoin_bound_of_root {p : Polynomial L} (p0 : p ≠ 0) (hc : ∀ k, p.coeff k ∈ Set.range (algebraMap K L)) {t : L}
    (ht : p.eval t = 0) :
    FinitelyGeneratedRelAlgClosedBase (Set.range (algebraMap K L)) (IntermediateField.adjoin K {t} : Set L) p.natDegree := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 hc)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [Polynomial.eval_map_algebraMap] at ht
  have hi : IsIntegral K t := IsAlgebraic.isIntegral ⟨q, q0, ht⟩
  have := IntermediateField.adjoin.finiteDimensional hi
  refine (quotient_coordinate_adjoin _).mono subset_rfl subset_rfl ?_
  rw [IntermediateField.adjoin.finrank hi, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t q0 ht)
theorem range_intermediate_field_map (E : IntermediateField K L) : Set.range (algebraMap E L) = (E : Set L) := Subtype.range_coe
theorem mem_valuation_subring_of_mem_adjoin {E : Subfield L} {s : Set L} (hK : ∀ a, algebraMap K L a ∈ E) (hs : s ⊆ E) :
    (IntermediateField.adjoin K s : Set L) ⊆ E :=
  IntermediateField.adjoin_le_iff (T := E.toIntermediateField hK).2 hs
theorem finite_dimensional_adjoin_finite [Algebra.IsAlgebraic K L] {ι : Type} [Finite ι] (x : ι → L) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
end
end SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1
