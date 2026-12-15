import P.Algebraic_M91589

noncomputable section

open Set w_arith.V.SchemeSetting_1

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem nonempty_projective_image_criterion_1 {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (ProjectiveImageCriterion k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem mem_of_integral_fraction (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def exists_bounded_commuting_matrix {d n : ℕ} {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) (t : K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Unit → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.compact_chart_density_gluing b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.compact_chart_density_gluing b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => t

private theorem auxiliary_bounds_and_entries_mem {d n : ℕ} {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) (t : K) (R : Subalgebra k K)
    (h : ∀ i, exists_bounded_commuting_matrix A t i ∈ R) : A.AuxiliarySizeBounds R ∧ t ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩

private theorem power_product_bound_of_domination {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {Y Y' V W L f s c : Γ} {e e' q : ℕ}
    (hY : 1 ≤ Y) (hq : e' ≤ q) (complex_function_pairing : Y ^ (e * q) * f ≤ L ^ (e * q) * W ^ e) (hdom : s * W ≤ Y' ^ e')
    (hY' : Y' ≤ Y) (hV : V ≤ Y) : V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ (c * L) ^ (e * q) := by
  have h_mem_1528 : Y ^ (e * e') ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hY))
  have hsplit : Y ^ (e * q) = Y ^ (e * (q - e')) * Y ^ (e * e') := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  have h1 : Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') ≤ L ^ (e * q) * Y ^ (e * e') := by
    calc Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') = Y ^ (e * q) * f * s ^ e := by
          rw [hsplit]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ L ^ (e * q) * W ^ e * s ^ e := mul_le_mul_left complex_function_pairing _
      _ = L ^ (e * q) * (s * W) ^ e := by rw [mul_pow, mul_assoc, mul_comm (W ^ e)]
      _ ≤ L ^ (e * q) * (Y ^ e') ^ e := mul_le_mul_right (pow_le_pow_left' (hdom.trans (pow_le_pow_left' hY' _)) _) _
      _ = L ^ (e * q) * Y ^ (e * e') := by rw [← pow_mul, mul_comm e' e]
  have h2 : Y ^ (e * (q - e')) * (f * s ^ e) ≤ L ^ (e * q) := by
    simpa only [mul_inv_cancel_right₀ h_mem_1528] using mul_le_mul_left h1 (Y ^ (e * e'))⁻¹
  calc V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ Y ^ (e * (q - e')) * (f * s ^ e) * c ^ (e * q) := by
        rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hV _) _) _
    _ ≤ L ^ (e * q) * c ^ (e * q) := mul_le_mul_left h2 _
    _ = (c * L) ^ (e * q) := by rw [mul_pow, mul_comm]

private theorem one_sub_epsilon_mul_le_ceiling_bound (ε : ℝ) (hε : 0 < ε) (e e' : ℕ) :
    (1 - ε) * ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1) : ℕ) : ℝ) ≤ ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e')) : ℕ) := by
  have hle : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
  have hceil : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ⌈ε⁻¹⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  push_cast [Nat.cast_sub hle]
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  nlinarith [mul_nonneg he lie_bracket_eq_zero_of_ne, mul_nonneg (mul_nonneg he lie_bracket_eq_zero_of_ne) (sub_nonneg.2 hceil), mul_nonneg he hε.le]

theorem core_structure_criterion : existence_hypothesis := by
  intro h_loc_4808 h_loc_19222 h_arg_10890 contains_special_linear_2 h_loc_19247 h_arg_1374 h_arg_10080 h_arg_3709 h_arg_2586 formHeight_1 h_loc_23090 hPos k K _ _ _ _ n d D y hinj hy0 hy1 hfin ε hε
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_loc_4808 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, 1, 1, one_pos, by push_cast; linarith, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0,
      fun a => ?_⟩⟩
    have hy : y a ∈ O := mem_of_integral_fraction O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [derivation_height, Matrix.det_isEmpty] using O.valuation_le_one ⟨y a, hy⟩
  | succ n =>
    have trace_bound_of_entry_bounds : HasTrdeg_1 k K (n + 1) := ⟨_, hb⟩
    have h_loc_3054 : Nonempty (ProjectiveImageCriterion k K) := nonempty_projective_image_criterion_1 y
    obtain ⟨A⟩ := h_loc_19222 k K (n + 1) d y h_loc_3054 trace_bound_of_entry_bounds hinj hy0 hy1
    obtain ⟨extend_rational_matrix_algebra, h_loc_5200⟩ := ((h_loc_4808 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have h_loc_2086 : exists_section_derivative_matrix A.D (y ∘ extend_rational_matrix_algebra) ≠ 0 := (((h_loc_4808 k K (n + 1)).2 A.D).2.1 trace_bound_of_entry_bounds _).1 h_loc_5200
    obtain ⟨c, hc⟩ := h_arg_10890 k K (n + 1) (d + 2) y A hinj
    obtain ⟨R, U, hU, hu⟩ := h_arg_1374 k K _ (n + 1) A.coordinate_derivation A.D (exists_bounded_commuting_matrix A (exists_section_derivative_matrix A.D (y ∘ extend_rational_matrix_algebra))⁻¹) h_loc_3054 A.basis A.dual
    obtain ⟨h_loc_8030, ht⟩ := auxiliary_bounds_and_entries_mem A _ R hu
    have h_loc_16461 := h_arg_2586 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_loc_8030 hU
    obtain ⟨N, map_polynomial_family_comp, T, hcov, hdisc⟩ := h_arg_3709 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_loc_8030 hU
    have h_loc_23792 := h_loc_23090 (n + 1) d N c (TorusCoordinateRealization R) U (TorusCoordinateRealization.exi_110 y) (A.weighted_norm_mul_le U c) T _ _ hU.matrix_bound_of_analytic_bound h_loc_16461.1
      (h_loc_16461.2 N map_polynomial_family_comp T hcov hdisc)
    have hindep := (h_arg_10080 k K (n + 1) R U A.coordinate_derivation (y ∘ extend_rational_matrix_algebra) A.D hU (fun i => (h_loc_8030.2.1 _).1) h_loc_2086 ht).1
    obtain ⟨s, e', hs, hdom⟩ := contains_special_linear_2 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    have tan_101 : 0 < e' * (⌈ε⁻¹⌉₊ + 1) + 1 := Nat.succ_pos _
    have h_loc_5649 : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
    have h_loc_9220 := hPos n d (TorusCoordinateRealization R) U (TorusCoordinateRealization.exi_110 y) (A.weighted_norm_mul_le U c) extend_rational_matrix_algebra hU.matrix_bound_of_analytic_bound hU.zero_set_constant_of_card_const.isOpen h_loc_16461.1 hindep
      h_loc_23792 ((e' * (⌈ε⁻¹⌉₊ + 1) + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨e, f, he, hf, complex_function_pairing⟩ := formHeight_1 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_loc_8030 hU _ tan_101 h_loc_9220
    obtain ⟨cc, hcc, hlv⟩ := ((h_loc_4808 k K (n + 1)).2 A.D).2.2 D
    refine ⟨e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1), e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e'),
      f * s ^ e * cc ^ (e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1)), Nat.mul_pos he tan_101, one_sub_epsilon_mul_le_ceiling_bound ε hε e e',
      mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs)) (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_loc_19247 k K (n + 1) d y (A.ring exi_122 : Set K) (A.z exi_122) (A.a exi_122) A.D O hy0 (A.exists_chart_for_parameter_fiber exi_122).2
      (fun x hx => analytic_polynomial_condition_of_special_linear x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    obtain ⟨h_arg_13547, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (y a)) Finset.univ_nonempty
    obtain ⟨i, hi⟩ := complex_function_pairing O exi_122 analytic_polynomial_condition_of_special_linear h_arg_13547
    obtain ⟨a', ha'⟩ := hdom i O hO
    have hY : 1 ≤ O.valuation (y h_arg_13547) := by simpa [hy1] using hamax 1 (Finset.mem_univ _)
    rw [hlv u, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [map_mul, map_pow] at hi ha'
    exact power_product_bound_of_domination hY h_loc_5649 (by rw [hu2]; exact hi) ha' (hamax a' (Finset.mem_univ _)) (hamax a (Finset.mem_univ _))

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
