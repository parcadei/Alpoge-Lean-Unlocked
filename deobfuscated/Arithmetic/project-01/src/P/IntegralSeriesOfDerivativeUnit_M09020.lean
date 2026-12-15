import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.ScaledBallMeanLeIntegral_M52004
import P.MapAevalEqZeroOfKerLe_M46843
import P.ExistsBoundedCounterexampleCondition_M62946

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106
noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : Equ_100}
  {ε : Alg_100 →+* PadicAlgCl p} {E : ℚ → Alg_100} {θ θ' : auxiliary_index_type n → Alg_100} {Φ Φ' : AdmissibleSubobjectAction L n} {τ : compatible_group_actions L}

theorem theta_eq_factor_mul_representative {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : auxiliary_index_type n} (h : m • a ∈ NondegenerateAdjointRepresentation n) :
    ∃ (b : FiniteRelationWitnesses n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : auxiliary_index_type n → k}, ThetaAdditionLaw E θ →
      θ a = E s * θ (exists_coordinate_slice_degree_lt_three b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := MonomialExpansion.mem_lattice_iff_int_pair.1 (show (m * c) • a ∈ NondegenerateAdjointRepresentation n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := MonomialExpansion.exists_slice_modulo z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.affine_map_intertwines.eve_101 (exists_coordinate_slice_degree_lt_three b) _ l)⟩

theorem smul_mem_of_equivalence {a a' : auxiliary_index_type n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ NondegenerateAdjointRepresentation n) : N • a' ∈ NondegenerateAdjointRepresentation n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem theta_character_norm_eq_one (h : ThetaAdditionLaw E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [MonomialExpansion.aeval_sum_eq_zero_iff_coeff h.affine_map_intertwines]
    | succ N ih => rw [pow_succ, ih, ← h.affine_map_intertwines.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    MonomialExpansion.character_double_eq_one h.affine_map_intertwines] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem exists_nonzero_homogeneous_substitution_1 {k : Type} [Field k] {E : ℚ → k} {θ : auxiliary_index_type n → k} (h : ThetaAdditionLaw E θ) (s : GermExpressionBound θ) {a : auxiliary_index_type n}
    (d : derivation_y_eq a) : ∃ b, exists_homogeneous_polynomial_over_algebra 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := MonomialExpansion.mem_lattice_iff_int_pair.1 (show 4 • l ∈ NondegenerateAdjointRepresentation n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := MonomialExpansion.exists_slice_modulo four_ne_zero e
  have := h.affine_map_intertwines.eve_101 (4 • a + exists_coordinate_slice_degree_lt_three b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (MonomialExpansion.affine_derivative_ne_zero h.affine_map_intertwines _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring Alg_100} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem two_ne_zero_2 : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem exists_integral_theta_scaling (h : ThetaAdditionLaw E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : Alg_100} (m0 : m ≠ 0)
    (b : ∀ b : FiniteRelationWitnesses n r, ‖ε (θ (exists_coordinate_slice_degree_lt_three b) / m)‖ ≤ 1) : ∃ ϑ : auxiliary_index_type n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    two_ne_zero_2 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := theta_eq_factor_mul_representative z ((by norm_num : 2 ∣ 8).trans d) (MonomialExpansion.smul_coordinate_mem two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, theta_character_norm_eq_one h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem exists_frobenius_lift_2 (f : padic_automorphism_condition ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : Alg_100) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem exists_nonzero_proportionality_factor {ι : Type} (q₀ : q ≠ 0) (f : padic_automorphism_condition ε q τ.1) {x x' : ι → R} {κ : Alg_100}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_mem_1338 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := exists_frobenius_lift_2 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_mem_1338⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := exists_frobenius_lift_2 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_mem_1338⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem theta_reduction_of_automorphy {e : ℚ → R} {ϑ : auxiliary_index_type n → R} {m : Alg_100} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : ThetaAdditionLaw (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : GermExpressionBound fun a => ρ (ϑ a))
    (c : WeightedAutomorphyFactor E θ Φ) (q₀ : q ≠ 0) (f : padic_automorphism_condition ε q τ.1) {a a' : auxiliary_index_type n} (d : derivation_y_eq a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, exists_homogeneous_polynomial_over_algebra 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * exists_homogeneous_polynomial_over_algebra 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : auxiliary_index_type n → FiniteRelationWitnesses n 4 → R,
      (∀ a b, exists_homogeneous_polynomial_over_algebra 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, exists_homogeneous_polynomial_over_algebra 4 E θ a b = m * x a b :=
    ⟨fun a b => e (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (4 • a)) * ϑ (4 • a + exists_coordinate_slice_degree_lt_three b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [exists_homogeneous_polynomial_over_algebra, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine exists_nonzero_proportionality_factor hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using exists_nonzero_homogeneous_substitution_1 k s d)
    (by simpa only [v] using exists_nonzero_homogeneous_substitution_1 k s (d.imp fun j => smul_mem_of_equivalence u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem exists_nonvanishing_relation_witness (h : ThetaAdditionLaw E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : PairedRepresentationBounds ε fun b : FiniteRelationWitnesses n r => θ (exists_coordinate_slice_degree_lt_three b)) :
    ∃ (m : Alg_100) (ϑ : auxiliary_index_type n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ CoordinateComplexityBounds fun b : FiniteRelationWitnesses n r => ρ (ϑ (exists_coordinate_slice_degree_lt_three b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, homogeneous_relation_matrix⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := exists_integral_theta_scaling hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact homogeneous_relation_matrix b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (exists_coordinate_slice_degree_lt_three b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem theta_addition_of_rescaling {R : Subring Alg_100} {F : Type} [Field F] (ρ : R →+* F) (h : ThetaAdditionLaw E θ) {e : ℚ → R} {ϑ : auxiliary_index_type n → R}
    {m : Alg_100} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    ThetaAdditionLaw (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  ThetaAdditionLaw.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : ThetaAdditionLaw E θ) (c : WeightedAutomorphyFactor E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : PairedRepresentationBounds ε fun b : FiniteRelationWitnesses n r => θ (exists_coordinate_slice_degree_lt_three b))
include h c t d z u

theorem integral_series_of_derivative_unit (f : padic_automorphism_condition ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := IntegralPolynomials_4.exists_alg_closed_valuation_extension ε
  obtain ⟨m, ϑ, m0, hθ, exists_integral_regular_representation⟩ := exists_nonvanishing_relation_witness hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (theta_character_norm_eq_one h s).le⟩
  have k := theta_addition_of_rescaling ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_2 (F := F) t
  have s := k.map_aeval_eq_zero_of_ker_le t' d z exists_integral_regular_representation
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, wei_121, hw⟩ := theta_reduction_of_automorphy hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := eq_of_coefficient_map_eq k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, smul_mem_of_equivalence e'.symm hy⟩).1
    ⟨w, wei_121, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end finite_place_sum.K

end
