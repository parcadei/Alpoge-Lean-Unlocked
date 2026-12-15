import Mathlib
import P.ValuativeRankOneBounds_M62595
import P.AdmissibleFormsIdentity_M23129
import P.RationalBoxApproximationHolds_M29849
import P.DetDenNeZero_M11879
import P.EllipticPolynomialMatrixIdentity_M71195
import P.DerivEqSubBaseValue_M40863
import P.ArithmeticScaleBounds_M27417
import P.IntermediateFieldPolynomialResult_M09605
import P.ExistsFiniteFieldParameters_M45035
import P.MatrixActionMemOfMapsLe_M93610
import P.EvalMapEqEvalRingHom_M09520
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

open MvPolynomial

noncomputable section

theorem complex_factor_eq_eisenstein_quotient {z : ℂ} (h : 0 < z.im) : AnalyticFieldExtensions_1.complex_differential_factor z = EllipticFunctionArithmetic.complex_differential_factor z := by
  rw [AnalyticFieldExtensions_1.complex_differential_factor, dif_pos h, EllipticFunctionArithmetic.J.ModularLinearIndependence.differential_factor_eq_modular_function_1 (show z ∈ EllipticFunctionArithmetic.matrix_point_compatibility from h)]

theorem countable_preimage_of_nonconstant (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (hnc : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : AnalyticFieldExtensions_1.Z.analytic_parameter_space | z s ∈ C}.Countable := by
  have e : {s : AnalyticFieldExtensions_1.Z.analytic_parameter_space | z s ∈ C} =
      ⋃ c ∈ C, {s : AnalyticFieldExtensions_1.Z.analytic_parameter_space | (z - algebraMap ℂ (AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => h_le_2024 _ ?_ ?_
  · exact AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.sub_mem h_analytic_18 (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem countable_differential_factor_fiber (a : ℂ) : {u : ℂ | u ∈ EllipticFunctionArithmetic.matrix_point_compatibility ∧ EllipticFunctionArithmetic.complex_differential_factor u = a}.Countable := by
  have := EllipticFunctionArithmetic.C.AnalyticWeierstrass_1.countable_special_linear_group_int
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ EllipticFunctionArithmetic.matrix_point_compatibility ∧ EllipticFunctionArithmetic.complex_differential_factor u = a} with h | ⟨u0, hu0, h_ne_28⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, h_loc_21321⟩
    obtain ⟨γ, hγ⟩ := EllipticFunctionArithmetic.J.elliptic_differential_property ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← EllipticFunctionArithmetic.J.ModularLinearIndependence.differential_factor_eq_modular_function_1 hu0, ← EllipticFunctionArithmetic.J.ModularLinearIndependence.differential_factor_eq_modular_function_1 hu, h_ne_28, h_loc_21321])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem countable_parameter_fibres (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : AnalyticFieldExtensions_1.Z.analytic_parameter_space | EllipticFunctionArithmetic.complex_differential_factor (z s) ∈ B}.Countable := by
  refine (countable_preimage_of_nonconstant h_le_2024 h_analytic_18 hnc (hB.biUnion fun a _ => countable_differential_factor_fiber a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem analytic_parameter_space_uncountable : ¬ (Set.univ : Set AnalyticFieldExtensions_1.Z.analytic_parameter_space).Countable := by
  intro h
  have h1 : Countable AnalyticFieldExtensions_1.Z.analytic_parameter_space := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk AnalyticFieldExtensions_1.Z.analytic_parameter_space ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem exists_small_relation_of_card_bound {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem differentiable_at_polynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem matrix_point_domain_infinite : EllipticFunctionArithmetic.matrix_point_compatibility.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

namespace AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

open MvPolynomial

noncomputable section

theorem aeval_eq_eval_complex {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem krull_dim_plane_curve_le_one (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have abv_100 := WithBot.coe_le_coe.mp h5
      simp at abv_100
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have abv_100 := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast abv_100
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem exists_curve_coordinate_support (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : EllipticFunctionArithmetic.FixedPairDecomposition 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := EllipticFunctionArithmetic.E.polynomial_conversion_property_2 ℂ 2 (Ideal.span {f}) hp (krull_dim_plane_curve_le_one f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [EllipticFunctionArithmetic.FixedPairDecomposition.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [aeval_eq_eval_complex] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [aeval_eq_eval_complex, map_mul, hx, mul_zero]

theorem exists_upper_triangular_factor (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : AnalyticFieldExtensions_1.Z.analytic_parameter_space → Fin 2 → ℂ)
    (h_loc_3456 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, pairing_sub_left, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set AnalyticFieldExtensions_1.Z.analytic_parameter_space) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact h_loc_3456 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := exists_small_relation_of_card_bound analytic_parameter_space_uncountable (Finset.countable_toSet _) _ hsub
  exact ⟨f, pairing_sub_left f (by simpa using hf), hfc⟩

def modular_coordinate_polynomial (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def exists_integer_multiple_polynomial (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def binary_mobius_transform (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (modular_coordinate_polynomial γ k ^ m k * exists_integer_multiple_polynomial γ k ^ (H.degreeOf k - m k))

theorem eval_mobius_polynomial (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (wed_100 : ∀ k, v k ∈ EllipticFunctionArithmetic.matrix_point_compatibility) :
    MvPolynomial.eval v (binary_mobius_transform γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (EllipticFunctionArithmetic.arithmeticAction_1 γ v) H := by
  rw [MvPolynomial.eval_eq' (EllipticFunctionArithmetic.arithmeticAction_1 γ v) H, Finset.mul_sum]
  simp only [binary_mobius_transform, modular_coordinate_polynomial, exists_integer_multiple_polynomial, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := EllipticFunctionArithmetic.I.MatrixDifferentiation.det_den_ne_zero (γ k) (wed_100 k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [EllipticFunctionArithmetic.arithmeticAction_1, EllipticFunctionArithmetic.exists_polynomial_mobius_transform]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem mobius_apply_inverse (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ EllipticFunctionArithmetic.matrix_point_compatibility) :
    EllipticFunctionArithmetic.exists_polynomial_mobius_transform γ (EllipticFunctionArithmetic.exists_polynomial_mobius_transform γ⁻¹ t) = t := by
  have h1 := EllipticFunctionArithmetic.I.mobius_transform_eq_smul γ⁻¹ ⟨t, ht⟩
  have h2 := EllipticFunctionArithmetic.I.mobius_transform_eq_smul γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem modular_substitution_ne_zero (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : binary_mobius_transform γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => EllipticFunctionArithmetic.matrix_point_compatibility) (fun _ => matrix_point_domain_infinite) fun t ht => ?_
  have ht' : ∀ k, t k ∈ EllipticFunctionArithmetic.matrix_point_compatibility := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => EllipticFunctionArithmetic.exists_polynomial_mobius_transform (γ k)⁻¹ (t k)
  have wed_100 : ∀ k, v k ∈ EllipticFunctionArithmetic.matrix_point_compatibility := fun k => EllipticFunctionArithmetic.I.MatrixDifferentiation.mobius_mem_of_mem _ (ht' k)
  have hact : EllipticFunctionArithmetic.arithmeticAction_1 γ v = t := funext fun k => mobius_apply_inverse (γ k) (ht' k)
  have e := eval_mobius_polynomial γ H v wed_100
  rw [hQ, map_zero, hact] at e
  have height_bound_prod : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (EllipticFunctionArithmetic.I.MatrixDifferentiation.det_den_ne_zero (γ k) (wed_100 k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left height_bound_prod)

end

end AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

namespace AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

open MvPolynomial

noncomputable section

abbrev lie_word_functionals : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem is_open_matrix_point_domain : IsOpen EllipticFunctionArithmetic.matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im

theorem exists_modular_transformation {a b : ℂ} (ha : a ∈ EllipticFunctionArithmetic.matrix_point_compatibility) (hb : b ∈ EllipticFunctionArithmetic.matrix_point_compatibility) (h : EllipticFunctionArithmetic.complex_differential_factor a = EllipticFunctionArithmetic.complex_differential_factor b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = EllipticFunctionArithmetic.exists_polynomial_mobius_transform g b := by
  obtain ⟨γ, hγ⟩ := EllipticFunctionArithmetic.J.elliptic_differential_property ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← EllipticFunctionArithmetic.J.ModularLinearIndependence.differential_factor_eq_modular_function_1 hb, ← EllipticFunctionArithmetic.J.ModularLinearIndependence.differential_factor_eq_modular_function_1 ha, h])
  refine ⟨γ, ?_⟩
  rw [EllipticFunctionArithmetic.I.mobius_transform_eq_smul γ ⟨b, hb⟩, ← hγ]

theorem mobius_transform_spec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ EllipticFunctionArithmetic.matrix_point_compatibility) :
    EllipticFunctionArithmetic.mobius_relation (γ : lie_word_functionals) a (EllipticFunctionArithmetic.exists_polynomial_mobius_transform γ a) := by
  have := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_modular_action γ ⟨a, ha⟩
  rwa [← EllipticFunctionArithmetic.I.mobius_transform_eq_smul] at this

theorem analytic_upper_half_plane_relation (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z w : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (h_lt_62 : w ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_arg_587 : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, z s ≠ z s') (h_arg_11274 : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] f = 0 →
      ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (countable_parameter_fibres h_le_2024 h_analytic_18 hz h_arg_587 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (countable_parameter_fibres h_le_2024 h_lt_62 hw h_arg_11274 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem analytic_pair_polynomial_relation (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z w : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_arg_587 : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : EllipticFunctionArithmetic.FixedPairDecomposition 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] f = 0}.Countable) :
    ∃ β : EllipticFunctionArithmetic.FinitePadicDifferentialData 2, EllipticFunctionArithmetic.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ EllipticFunctionArithmetic.R, ![z s, w s] = EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)}.Countable := by
  obtain ⟨𝓑, h_arg_14045, h_arg_8859, vanish_of_mul_vec_eq_zero, hV0, hcov⟩ := EllipticFunctionArithmetic.P.exists_embedding_of_discriminant_dvd 2 C hS
  have := EllipticFunctionArithmetic.C.AnalyticWeierstrass_1.countable_special_linear_group_int
  set A := {s | MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] f = 0} with h_arg_14139
  set CoprimeTripleSequence := {s : AnalyticFieldExtensions_1.Z.analytic_parameter_space | EllipticFunctionArithmetic.complex_differential_factor (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' vanish_of_mul_vec_eq_zero} with h_arg_12849
  have h_loc_24408 : CoprimeTripleSequence.Countable := countable_parameter_fibres h_le_2024 h_analytic_18 hz h_arg_587 ((hV0.image _).countable)
  have hA' : ¬ (A \ CoprimeTripleSequence).Countable := by
    intro h
    refine hA ((h.union h_loc_24408).mono fun s hs => ?_)
    by_cases hb : s ∈ CoprimeTripleSequence
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    h_arg_14045.countable.prod Set.countable_univ
  have hsub : A \ CoprimeTripleSequence ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ EllipticFunctionArithmetic.R, ![z s, w s] = EllipticFunctionArithmetic.arithmeticAction_1 p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have h_loc_20426 : ∀ k : Fin 2, ![z s, w s] k ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = EllipticFunctionArithmetic.exists_polynomial_mobius_transform g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply exists_modular_transformation (h_loc_20426 k) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points β (EllipticFunctionArithmetic.subset_matrix_point_compatibility hu) k)
        fin_cases k
        · simpa [EllipticFunctionArithmetic.complex_coordinate_transform_1] using e.symm
        · simpa [EllipticFunctionArithmetic.complex_coordinate_transform_1] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := exists_small_relation_of_card_bound hA' hI _ hsub
  exact ⟨β, h_arg_8859 β hβ, γ, hc⟩

theorem modular_pair_differential_relation (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z w : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (h_arg_587 : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, z s ≠ z s') (β : EllipticFunctionArithmetic.FinitePadicDifferentialData 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ EllipticFunctionArithmetic.R, ![z s, w s] = EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)}.Countable) :
    ¬ {u | u ∈ EllipticFunctionArithmetic.R ∧ ∃ s : AnalyticFieldExtensions_1.Z.analytic_parameter_space, ![z s, w s] = EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => countable_preimage_of_nonconstant h_le_2024 h_analytic_18 h_arg_587
    (Set.countable_singleton (EllipticFunctionArithmetic.exists_polynomial_mobius_transform (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [EllipticFunctionArithmetic.arithmeticAction_1] using this

theorem elliptic_polynomial_vanishing (β : EllipticFunctionArithmetic.FinitePadicDifferentialData 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (h_loc_10601 : U ⊆ EllipticFunctionArithmetic.R) (h_loc_12974 : ∀ u ∈ U, MvPolynomial.eval (EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)) H = 0) :
    ¬ EllipticFunctionArithmetic.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, MvPolynomial.eval (β.β u) (binary_mobius_transform γ H) = 0 := by
    refine EllipticFunctionArithmetic.I.MatrixDifferentiation.eq_zero_of_uncountable_zeros ?_ (h_loc_10601.trans EllipticFunctionArithmetic.subset_matrix_point_compatibility) hU ?_
    · intro u hu
      exact (differentiable_at_polynomial_eval _ fun k => EllipticFunctionArithmetic.I.MatrixDifferentiation.differentiable_at_beta β hu k).differentiableWithinAt
    · intro u hu
      rw [eval_mobius_polynomial γ H _ (fun k => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points β (EllipticFunctionArithmetic.subset_matrix_point_compatibility (h_loc_10601 hu)) k),
        h_loc_12974 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (binary_mobius_transform γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact modular_substitution_ne_zero γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def transform_lie_functional (g : lie_word_functionals) : lie_word_functionals := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem mobius_relation_inverse {g : lie_word_functionals} {a b : ℂ} (h : EllipticFunctionArithmetic.mobius_relation g a b) : EllipticFunctionArithmetic.mobius_relation (transform_lie_functional g) b a := by
  have hd : (transform_lie_functional g).det = g.det := by
    simp [transform_lie_functional, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [transform_lie_functional, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem exists_mobius_relation_1 (C : EllipticFunctionArithmetic.FixedPairDecomposition 2) (hS : ∀ k, k ∈ C.S) (β : EllipticFunctionArithmetic.FinitePadicDifferentialData 2) (hβ : EllipticFunctionArithmetic.Over β C)
    (hni : ¬ EllipticFunctionArithmetic.Indep β Finset.univ) :
    ∃ g : lie_word_functionals, ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, EllipticFunctionArithmetic.mobius_relation g (β.β u 0) (β.β u 1) := by
  rcases EllipticFunctionArithmetic.I.admissible_forms_identity 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨transform_lie_functional g, fun u hu => mobius_relation_inverse (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem mobius_relation_of_arithmetic_action (β : EllipticFunctionArithmetic.FinitePadicDifferentialData 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : lie_word_functionals)
    (hg : ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, EllipticFunctionArithmetic.mobius_relation g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ EllipticFunctionArithmetic.R)
    (he : ![a, b] = EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)) :
    EllipticFunctionArithmetic.mobius_relation ((γ 1 : lie_word_functionals) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : lie_word_functionals))) a b := by
  have hu' := EllipticFunctionArithmetic.subset_matrix_point_compatibility hu
  have h0 := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points β hu' 0
  have h_loc_10182 := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points β hu' 1
  have ha : a = EllipticFunctionArithmetic.exists_polynomial_mobius_transform (γ 0) (β.β u 0) := by simpa [EllipticFunctionArithmetic.arithmeticAction_1] using congrFun he 0
  have hb : b = EllipticFunctionArithmetic.exists_polynomial_mobius_transform (γ 1) (β.β u 1) := by simpa [EllipticFunctionArithmetic.arithmeticAction_1] using congrFun he 1
  have c1 : EllipticFunctionArithmetic.mobius_relation (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : lie_word_functionals) a (β.β u 0) := by
    have := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_inverse_relation (γ 0) ⟨β.β u 0, h0⟩
    rw [← EllipticFunctionArithmetic.I.mobius_transform_eq_smul] at this
    rw [ha]; exact this
  have curve_point_vanishing_of_fiber_hypotheses : EllipticFunctionArithmetic.mobius_relation (γ 1 : lie_word_functionals) (β.β u 1) b := by rw [hb]; exact mobius_transform_spec (γ 1) h_loc_10182
  exact EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp (EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp c1 (hg u hu')) curve_point_vanishing_of_fiber_hypotheses

theorem analytic_relation_of_uncountable_set (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z w : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (h_lt_62 : w ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball) (g : lie_word_functionals) (A : Set AnalyticFieldExtensions_1.Z.analytic_parameter_space) (hA : ¬ A.Countable)
    (h_le_3989 : ∀ s ∈ A, EllipticFunctionArithmetic.mobius_relation g (z s) (w s)) : ∀ s, EllipticFunctionArithmetic.mobius_relation g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball := by
    have e : F = (algebraMap ℂ (AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.sub_mem
      (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.add_mem (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.mul_mem (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.algebraMap_mem _) h_analytic_18) (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.algebraMap_mem _))
      (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.mul_mem h_lt_62
        (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.add_mem (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.mul_mem (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.algebraMap_mem _) h_analytic_18) (AnalyticFieldExtensions_1.Z.analytic_on_complex_ball.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra eva_108
    exact hA ((h_le_2024 F hF eva_108).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(h_le_3989 s hs).2, sub_self])
  intro s
  exact ⟨(h_le_3989 s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def eval_lie_word (g : lie_word_functionals) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem mobius_eq_of_relation {g : lie_word_functionals} {u x : ℂ} (hu : 0 < u.im) (h : EllipticFunctionArithmetic.mobius_relation g u x) : eval_lie_word g u = x := by
  have hd := EllipticFunctionArithmetic.J.ModularLinearIndependence.det_den_ne_zero hu h
  rw [eval_lie_word, h.2, mul_div_assoc, div_self hd, mul_one]

theorem mobius_im_pos {g : lie_word_functionals} (dif_105 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (eval_lie_word g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_denominator_ne_zero hu dif_105.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast dif_105
  have e : (eval_lie_word g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [eval_lie_word, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem differentiable_at_mobius {g : lie_word_functionals} (dif_105 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (eval_lie_word g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_denominator_ne_zero hu dif_105.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

namespace AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

open MvPolynomial

noncomputable section

theorem mobius_polynomial_relation (h_le_2024 : AnalyticFieldExtensions_1.Z.rank_one_analytic_subfield_condition) {z w : AnalyticFieldExtensions_1.Z.analytic_parameter_space → ℂ} (h_analytic_18 : z ∈ AnalyticFieldExtensions_1.Z.analytic_on_complex_ball)
    (hz : ∀ s, 0 < (z s).im) (h_arg_587 : ∃ s s' : AnalyticFieldExtensions_1.Z.analytic_parameter_space, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (symmetric_shear_conjugation : lie_word_functionals) (dif_105 : 0 < symmetric_shear_conjugation.det) (exists_preimage_of_mem_degree_zero : Set AnalyticFieldExtensions_1.Z.analytic_parameter_space) (h_ne_zero_861 : ¬ exists_preimage_of_mem_degree_zero.Countable)
    (hrel : ∀ s ∈ exists_preimage_of_mem_degree_zero, EllipticFunctionArithmetic.mobius_relation symmetric_shear_conjugation (z s) (w s))
    (h_loc_3456 : ∀ s, MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] G = 0) :
    ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor u, EllipticFunctionArithmetic.complex_differential_factor (eval_lie_word symmetric_shear_conjugation u)] G = 0 := by
  have blo_104 := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.1.1
  have h_loc_3793 : ∀ v ∈ EllipticFunctionArithmetic.matrix_point_compatibility, DifferentiableAt ℂ EllipticFunctionArithmetic.complex_differential_factor v := fun v wed_100 =>
    blo_104.differentiableAt (is_open_matrix_point_domain.mem_nhds wed_100)
  refine EllipticFunctionArithmetic.I.MatrixDifferentiation.eq_zero_of_uncountable_zeros (T := z '' exists_preimage_of_mem_degree_zero) ?_ ?_ ?_ ?_
  · intro u hu
    refine (differentiable_at_polynomial_eval G (f := fun u => ![EllipticFunctionArithmetic.complex_differential_factor u, EllipticFunctionArithmetic.complex_differential_factor (eval_lie_word symmetric_shear_conjugation u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using h_loc_3793 u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (h_loc_3793 _ (mobius_im_pos dif_105 hu)).comp u (differentiable_at_mobius dif_105 hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply h_ne_zero_861
    refine (hT.biUnion fun t _ => countable_preimage_of_nonconstant h_le_2024 h_analytic_18 h_arg_587 (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [mobius_eq_of_relation (hz s) (hrel s hs)]
    exact h_loc_3456 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : lie_word_functionals) (hp1 : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g1)
    (hp2 : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g2) (exists_normalized_moment_derivative : g1.det = N) (has_deriv_at_linear_mul_difference : g2.det = N)
    (h : ∀ u ∈ EllipticFunctionArithmetic.matrix_point_compatibility, P (EllipticFunctionArithmetic.complex_differential_factor u) (EllipticFunctionArithmetic.complex_differential_factor (eval_lie_word g1 u))) :
    ∀ τ ∈ EllipticFunctionArithmetic.matrix_point_compatibility, P (EllipticFunctionArithmetic.complex_differential_factor τ) (EllipticFunctionArithmetic.complex_differential_factor (eval_lie_word g2 τ)) := by
  intro τ hτ
  have h_loc_25007 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := EllipticFunctionArithmetic.J.finite_matrix_result g1 hp1 (by rw [exists_normalized_moment_derivative]; exact h_loc_25007)
  obtain ⟨δ, δ', hg2⟩ := EllipticFunctionArithmetic.J.finite_matrix_result g2 hp2 (by rw [has_deriv_at_linear_mul_difference]; exact h_loc_25007)
  rw [exists_normalized_moment_derivative] at hg1
  rw [has_deriv_at_linear_mul_difference] at hg2
  have hJ1 := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate
  set v := EllipticFunctionArithmetic.exists_polynomial_mobius_transform δ τ with h_arg_12360
  have wed_100 : v ∈ EllipticFunctionArithmetic.matrix_point_compatibility := EllipticFunctionArithmetic.I.MatrixDifferentiation.mobius_mem_of_mem δ hτ
  set u := EllipticFunctionArithmetic.exists_polynomial_mobius_transform γ⁻¹ v with h_arg_9824
  have hu : u ∈ EllipticFunctionArithmetic.matrix_point_compatibility := EllipticFunctionArithmetic.I.MatrixDifferentiation.mobius_mem_of_mem _ wed_100
  have h_loc_15339 : (N : ℂ) * v ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) wed_100
  have e1 : eval_lie_word g1 u = EllipticFunctionArithmetic.exists_polynomial_mobius_transform γ' ((N : ℂ) * v) := by
    apply mobius_eq_of_relation hu
    have c1 : EllipticFunctionArithmetic.mobius_relation (γ : lie_word_functionals) u v := by
      have := mobius_transform_spec γ hu
      rwa [h_arg_9824, mobius_apply_inverse γ wed_100] at this
    have c2 := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_dilation N hN v
    have curve_point_vanishing_of_fiber_hypotheses := mobius_transform_spec γ' h_loc_15339
    have := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp (EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp c1 c2) curve_point_vanishing_of_fiber_hypotheses
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : eval_lie_word g2 τ = EllipticFunctionArithmetic.exists_polynomial_mobius_transform δ' ((N : ℂ) * v) := by
    apply mobius_eq_of_relation hτ
    have c1 : EllipticFunctionArithmetic.mobius_relation (δ : lie_word_functionals) τ v := mobius_transform_spec δ hτ
    have c2 := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_dilation N hN v
    have curve_point_vanishing_of_fiber_hypotheses := mobius_transform_spec δ' h_loc_15339
    have := EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp (EllipticFunctionArithmetic.J.ModularLinearIndependence.mobius_relation_comp c1 c2) curve_point_vanishing_of_fiber_hypotheses
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : EllipticFunctionArithmetic.complex_differential_factor u = EllipticFunctionArithmetic.complex_differential_factor τ := by
    rw [h_arg_9824, EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 γ⁻¹ wed_100, h_arg_12360, EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 δ hτ]
  rw [e1, EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 γ' h_loc_15339, ju] at h0
  rw [e2, EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 δ' h_loc_15339]
  exact h0

theorem linear_map_of_spanning_kernel {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem residue_eq_of_linear_relations (p q r s : ℤ) (dif_105 : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have h_loc_25007 : (0 : ℤ) < N := by exact_mod_cast hN
  have commuting_matrix_polynomial_relation : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst commuting_matrix_polynomial_relation
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have h_loc_24629 : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have tan_101 : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst tan_101
  rcases hs with h | h <;> subst h <;> omega

theorem shift_eq_of_differential_factor_eq {τ : ℂ} (hτ : 0 < τ.im) (commute_adjoin_of_commute_pow : ¬ EllipticFunctionArithmetic.IsCM_1 (EllipticFunctionArithmetic.complex_differential_factor τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : EllipticFunctionArithmetic.complex_differential_factor ((τ + b) / N) = EllipticFunctionArithmetic.complex_differential_factor ((τ + b') / N)) : b = b' := by
  have h_le_2560 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have log_size_le : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ log_size_le
  obtain ⟨δ, hδ⟩ := exists_modular_transformation (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with h_arg_10601
  set t' := (τ + b') / N with h_arg_7996
  set p : ℤ := (δ : lie_word_functionals) 0 0
  set q : ℤ := (δ : lie_word_functionals) 0 1
  set r : ℤ := (δ : lie_word_functionals) 1 0
  set s : ℤ := (δ : lie_word_functionals) 1 1
  have dif_105 : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := EllipticFunctionArithmetic.I.MatrixDifferentiation.det_den_ne_zero δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [h_arg_10601]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [h_arg_7996]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have commutator_of_weight_vector : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := linear_map_of_spanning_kernel hτ _ _ commutator_of_weight_vector
    exact residue_eq_of_linear_relations p q r s dif_105 N b b' hN hb hb' hr h1 h0
  · exfalso
    apply commute_adjoin_of_commute_pow
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact EllipticFunctionArithmetic.J.ModularLinearIndependence.differential_factor_eq_modular_function_1 hτ

def specialize_first_variable (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem eval_specialize_first (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (specialize_first_variable G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [specialize_first_variable]
  | add p q hp hq => simp only [specialize_first_variable, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [specialize_first_variable, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem nat_degree_specialize_first_le (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (specialize_first_variable G x).natDegree ≤ G.degreeOf 1 := by
  rw [specialize_first_variable, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem finite_zero_specializations (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | specialize_first_variable G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | specialize_first_variable G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v wed_100
    have h0 := wed_100 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← eval_specialize_first, h0]
    simp

end

end AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

namespace AnalyticFieldExtensions_1.Z

open MvPolynomial AnalyticFieldExtensions_1.Z.PolynomialDifferential_4

theorem adjoint_eigenvalue_of_geometry (h_le_2024 : rank_one_analytic_subfield_condition) : adjoint_mem_and_neg_eigenvalue := by
  intro z w h_analytic_18 h_lt_62 hz hw h_arg_587 h_arg_11274 H G hH hG h_loc_9833 h_loc_3456
  have h_loc_12320 : ∀ s, MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s), EllipticFunctionArithmetic.complex_differential_factor (w s)] G = 0 := fun s => by
    rw [← complex_factor_eq_eisenstein_quotient (hz s), ← complex_factor_eq_eisenstein_quotient (hw s)]; exact h_loc_3456 s
  obtain ⟨f, hfp, hfA⟩ := exists_upper_triangular_factor G hG _ h_loc_12320
  obtain ⟨C, hV, hS⟩ := exists_curve_coordinate_support f hfp
  have h_mem_2148 : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (analytic_upper_half_plane_relation h_le_2024 h_analytic_18 h_lt_62 hz hw h_arg_587 h_arg_11274 f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := analytic_pair_polynomial_relation h_le_2024 h_analytic_18 hz hw h_arg_587 f C ⟨0, h_mem_2148 0⟩ hV hfA
  have hU := modular_pair_differential_relation h_le_2024 h_analytic_18 h_arg_587 β γ hA'
  have h_loc_12974 : ∀ u ∈ {u | u ∈ EllipticFunctionArithmetic.R ∧ ∃ s : analytic_parameter_space, ![z s, w s] = EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)},
      MvPolynomial.eval (EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact h_loc_9833 s
  have hni := elliptic_polynomial_vanishing β γ H hH _ hU (fun u hu => hu.1) h_loc_12974
  obtain ⟨g, hg⟩ := exists_mobius_relation_1 C h_mem_2148 β hβ hni
  have h_loc_2859 : ∀ s ∈ {s | ∃ u ∈ EllipticFunctionArithmetic.R, ![z s, w s] = EllipticFunctionArithmetic.arithmeticAction_1 γ (β.β u)},
      EllipticFunctionArithmetic.mobius_relation ((γ 1 : lie_word_functionals) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : lie_word_functionals)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact mobius_relation_of_arithmetic_action β γ g hg hu he
  have szp_100 := analytic_relation_of_uncountable_set h_le_2024 h_analytic_18 h_lt_62 _ _ hA' h_loc_2859
  set g' : lie_word_functionals := (γ 1 : lie_word_functionals) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : lie_word_functionals))
  set N : ℕ := (g'.det / (EllipticFunctionArithmetic.J.continuous_at_gram_of_coordinates g' : ℤ) ^ 2).toNat
  have orbit_height : ∀ s, EllipticFunctionArithmetic.complex_polynomial_relation N (EllipticFunctionArithmetic.complex_differential_factor (z s)) (EllipticFunctionArithmetic.complex_differential_factor (w s)) := fun s =>
    EllipticFunctionArithmetic.J.polynomial_matrix_criterion_1.1 g' (z s) (w s) (hz s) (szp_100 s)
  have hex : ∀ s, ∃ symmetric_shear_conjugation : lie_word_functionals, EllipticFunctionArithmetic.J.satisfies_hypersurface_equations symmetric_shear_conjugation ∧ symmetric_shear_conjugation.det = N ∧ EllipticFunctionArithmetic.mobius_relation symmetric_shear_conjugation (z s) (w s) := fun s =>
    EllipticFunctionArithmetic.J.polynomial_matrix_criterion_1.2 N (z s) (w s) (hz s) (hw s) (orbit_height s)
  have hcM : Countable lie_word_functionals := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨symmetric_shear_conjugation, -, hg0⟩ := exists_small_relation_of_card_bound analytic_parameter_space_uncountable Set.countable_univ
    (fun symmetric_shear_conjugation : lie_word_functionals => {s | EllipticFunctionArithmetic.J.satisfies_hypersurface_equations symmetric_shear_conjugation ∧ symmetric_shear_conjugation.det = N ∧ EllipticFunctionArithmetic.mobius_relation symmetric_shear_conjugation (z s) (w s)})
    (fun s _ => by
      obtain ⟨symmetric_shear_conjugation, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨symmetric_shear_conjugation, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | EllipticFunctionArithmetic.J.satisfies_hypersurface_equations symmetric_shear_conjugation ∧ symmetric_shear_conjugation.det = N ∧ EllipticFunctionArithmetic.mobius_relation symmetric_shear_conjugation (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := EllipticFunctionArithmetic.J.ModularLinearIndependence.pos_of_complex_polynomial_relation (orbit_height s1)
  have h_loc_2247 : 0 < symmetric_shear_conjugation.det := by rw [hs1.2.1]; exact_mod_cast hN
  have h_loc_3201 := mobius_polynomial_relation h_le_2024 h_analytic_18 hz h_arg_587 G symmetric_shear_conjugation h_loc_2247 _ hg0 (fun s hs => hs.2.2) h_loc_12320
  have h_loc_9509 : {s : analytic_parameter_space | EllipticFunctionArithmetic.complex_differential_factor (z s) ∈ {x | specialize_first_variable G x = 0} ∪ {x | EllipticFunctionArithmetic.IsCM_1 x}}.Countable :=
    countable_parameter_fibres h_le_2024 h_analytic_18 hz h_arg_587
      ((finite_zero_specializations G hG).countable.union EllipticFunctionArithmetic.C.IntegralFieldExtensions.countable_cm_points)
  obtain ⟨s0, hs0⟩ : ∃ s0 : analytic_parameter_space, s0 ∉ {s : analytic_parameter_space | EllipticFunctionArithmetic.complex_differential_factor (z s) ∈ {x | specialize_first_variable G x = 0} ∪ {x | EllipticFunctionArithmetic.IsCM_1 x}} := by
    by_contra eva_108
    push Not at eva_108
    exact analytic_parameter_space_uncountable (h_loc_9509.mono fun s _ => eva_108 s)
  have tan_101 : specialize_first_variable G (EllipticFunctionArithmetic.complex_differential_factor (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have commute_adjoin_of_commute_pow : ¬ EllipticFunctionArithmetic.IsCM_1 (EllipticFunctionArithmetic.complex_differential_factor (z s0)) := fun h => hs0 (Or.inr h)
  have scaled_root_bound : ∀ b < N, MvPolynomial.eval ![EllipticFunctionArithmetic.complex_differential_factor (z s0), EllipticFunctionArithmetic.complex_differential_factor ((z s0 + b) / N)] G = 0 := by
    intro b _
    let analytic_polynomial_bound_3 : lie_word_functionals := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations analytic_polynomial_bound_3 := fun d hd => isUnit_of_dvd_one (by simpa [analytic_polynomial_bound_3] using hd 0 0)
    have h_loc_14898 : analytic_polynomial_bound_3.det = N := by simp [analytic_polynomial_bound_3, Matrix.det_fin_two]
    have h_monic_27 : eval_lie_word analytic_polynomial_bound_3 (z s0) = (z s0 + b) / N := by simp [eval_lie_word, analytic_polynomial_bound_3]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN symmetric_shear_conjugation analytic_polynomial_bound_3 hs1.1 hMp hs1.2.1 h_loc_14898
      h_loc_3201 (z s0) (hz s0)
    rwa [h_monic_27] at this
  have hinj : Set.InjOn (fun b : ℕ => EllipticFunctionArithmetic.complex_differential_factor ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => shift_eq_of_differential_factor_eq (hz s0) commute_adjoin_of_commute_pow hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => EllipticFunctionArithmetic.complex_differential_factor ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => EllipticFunctionArithmetic.complex_differential_factor ((z s0 + b) / N)).val ⊆
      (specialize_first_variable G (EllipticFunctionArithmetic.complex_differential_factor (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots tan_101).mpr (by
      rw [Polynomial.IsRoot, eval_specialize_first]; exact scaled_root_bound b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := nat_degree_specialize_first_le G _
  · rw [complex_factor_eq_eisenstein_quotient (hz s), complex_factor_eq_eisenstein_quotient (hw s)]
    exact orbit_height s

end AnalyticFieldExtensions_1.Z
