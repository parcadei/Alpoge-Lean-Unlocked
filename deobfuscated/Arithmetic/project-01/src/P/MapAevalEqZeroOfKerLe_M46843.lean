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
import P.RiemannThetaAddition_M29784
import P.PowMulMemOfSpanMulLe_M15561
import P.DifferentialCertificateScalarNeZero_M60682
import P.AdmissibleSubobjectAction_M57335

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106
noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : auxiliary_index_type n → k} {a a' b b' : auxiliary_index_type n}

theorem period_matrix_intertwining_2 {e : Alg_100 →+* ℂ} {Ω c} {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100} (h : PadicComplexRealization e Ω c E θ) : ThetaAdditionLaw E θ :=
  ⟨EvenThetaCharacter.matrix_bound_of_split_map e.injective (RingHom.id _) (compatible_derivation.differential_certificate_scalar_ne_zero h) (by
    simpa only [h.ex, ← h.exists_rational_intertwiner_of_weight_vanishing] using automorphic_norm_of_orbit_approximation h.sg (r := 2) two_ne_zero), compatible_derivation.theta_product_addition h⟩

theorem ThetaAdditionLaw.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : auxiliary_index_type n → R} {c : k} (c₀ : c ≠ 0)
    (h : ThetaAdditionLaw (fun t => f (E t)) fun a => c * f (θ a)) : ThetaAdditionLaw (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨EvenThetaCharacter.matrix_bound_of_split_map i φ c₀ h.affine_map_intertwines, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : FiniteRelationWitnesses n 2, E (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j)) * ∏ i, θ (a i + exists_coordinate_slice_degree_lt_three b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.exists_shift_norm_prod_ge a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem theta_character_root_of_unity (h : EvenThetaCharacter 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (PolynomialSystems.theta_character_int_mul_ne_zero h _ t).1, ← MonomialExpansion.character_double_eq_one h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem abs_value_root_of_unity {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem exists_theta_representative (h : EvenThetaCharacter 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ NondegenerateAdjointRepresentation n) :
    ∃ (c : FiniteRelationWitnesses n m) (t : ℚ), θ a = E t * θ (exists_coordinate_slice_degree_lt_three c) := by
  obtain ⟨c, e⟩ := PolynomialSystems.exists_relation_mod_adjoint z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (exists_coordinate_slice_degree_lt_three c) a).symm).trans (h.eve_101 _ _ e)⟩

theorem theta_fourth_power_identity_2 (h : ThetaAdditionLaw E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : FiniteRelationWitnesses n m → FiniteRelationWitnesses n 2 → FiniteRelationWitnesses n m) (w : FiniteRelationWitnesses n m → FiniteRelationWitnesses n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (exists_coordinate_slice_degree_lt_three t) ^ 4 = ∑ b, E (w t b) * (θ (exists_coordinate_slice_degree_lt_three (s t b)) * θ (exists_coordinate_slice_degree_lt_three b) ^ 3) := by
  choose s w e using fun (x : FiniteRelationWitnesses n m) (b : FiniteRelationWitnesses n 2) =>
    exists_theta_representative h.affine_map_intertwines z (a := 2 • exists_coordinate_slice_degree_lt_three x + exists_coordinate_slice_degree_lt_three b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (MonomialExpansion.smul_coordinate_mem z x) 2) (PolynomialSystems.up d (MonomialExpansion.smul_coordinate_mem two_ne_zero b)))
  refine ⟨s, fun t b => auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (2 • exists_coordinate_slice_degree_lt_three t) + w t b, fun t => ?_⟩
  have := h.exists_shift_norm_prod_ge ![2 • exists_coordinate_slice_degree_lt_three t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • exists_coordinate_slice_degree_lt_three t, 0, 0, 0] : Fin 4 → auxiliary_index_type n) j = 2 • exists_coordinate_slice_degree_lt_three t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • exists_coordinate_slice_degree_lt_three t = exists_coordinate_slice_degree_lt_three t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.affine_map_intertwines.even,
    show 2 • exists_coordinate_slice_degree_lt_three t - exists_coordinate_slice_degree_lt_three t = exists_coordinate_slice_degree_lt_three t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.affine_map_intertwines.add]
  ring

theorem quartic_absolute_value_bound {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem absolute_value_quartic_bound {K T : Type} [Field K] [Fintype T] {X : T → K} {a : FiniteRelationWitnesses n 2 → K}
    {s : T → FiniteRelationWitnesses n 2 → T} {w : T → FiniteRelationWitnesses n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨quartic_absolute_value_bound h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using quartic_absolute_value_bound (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem exists_nsmul_mem_adjoint (a : auxiliary_index_type n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ NondegenerateAdjointRepresentation n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have is_compatible_lie_extension : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ NondegenerateAdjointRepresentation n := MonomialExpansion.mem_lattice_iff_int_pair.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 is_compatible_lie_extension, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem ThetaAdditionLaw.le (h : ThetaAdditionLaw E θ) (v : AbsoluteValue k ℝ) (a : auxiliary_index_type n) :
    (∃ b : FiniteRelationWitnesses n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (exists_coordinate_slice_degree_lt_three b))) ∧
      (IsNonarchimedean v → ∃ b : FiniteRelationWitnesses n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (exists_coordinate_slice_degree_lt_three b))) := by
  obtain ⟨N, z, l⟩ := exists_nsmul_mem_adjoint a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := theta_fourth_power_identity_2 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := exists_theta_representative h.affine_map_intertwines z' (PolynomialSystems.up (dvd_mul_left N 2) l)
  have := absolute_value_quartic_bound (X := fun t => θ (exists_coordinate_slice_degree_lt_three t)) (a := fun b => θ (exists_coordinate_slice_degree_lt_three b)) e v
    (fun t b => abs_value_root_of_unity v (theta_character_root_of_unity h.affine_map_intertwines _)) c
  rwa [u, mul_left_comm, map_mul, abs_value_root_of_unity v (theta_character_root_of_unity h.affine_map_intertwines _), one_mul]

theorem exists_nonvanishing_theta_shift (h : ThetaAdditionLaw E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → auxiliary_index_type n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ NondegenerateAdjointRepresentation n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.exists_shift_norm_prod_ge fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨exists_coordinate_slice_degree_lt_three b, MonomialExpansion.smul_coordinate_mem two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem ThetaAdditionLaw.map_aeval_eq_zero_of_ker_le (h : ThetaAdditionLaw E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : CoordinateComplexityBounds fun b : FiniteRelationWitnesses n r => θ (exists_coordinate_slice_degree_lt_three b) ≠ 0) : GermExpressionBound θ := by
  let P : auxiliary_index_type n → Prop := fun a => ∃ b, 2 • b ∈ NondegenerateAdjointRepresentation n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have exists_subst_hom_preserving_constant : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, deformed_anticommutator⟩ ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩
    obtain ⟨b, evr_100, blm_100⟩ := exists_nonvanishing_theta_shift h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [deformed_anticommutator, deformed_anticommutator, y2, (h.affine_map_intertwines.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem mixed_anticommutator_eq_scaled_delta x1) evr_100
    · convert blm_100 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ NondegenerateAdjointRepresentation n → ∃ b, 4 • b ∈ NondegenerateAdjointRepresentation n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := PolynomialSystems.exists_relation_mod_adjoint z (PolynomialSystems.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨exists_coordinate_slice_degree_lt_three c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ exists_subst_hom_preserving_constant (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ NondegenerateAdjointRepresentation n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have transpose_mul_form_eq_form_mul : ∀ {b}, 4 • b ∈ NondegenerateAdjointRepresentation n → P b := fun {b} l => by
    obtain ⟨x, x1, deformed_anticommutator⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert exists_subst_hom_preserving_constant (exists_subst_hom_preserving_constant (p0 deformed_anticommutator) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 deformed_anticommutator) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, deformed_anticommutator⟩
    have := exists_nonvanishing_theta_shift h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [deformed_anticommutator, f2, (h.affine_map_intertwines.even _).trans_ne f2, f2]) 0
    convert exists_subst_hom_preserving_constant (transpose_mul_form_eq_form_mul (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end finite_place_sum.K

end
