import P.SpecializeMinorSum_M50179
import P.LocalRingMulMem_M85116
import P.ExistsChartEvalHom_M24410

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem homogeneous_chart_comparison {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)}
    (ψ : chart_prime_subring Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.exists_chart_for_parameter_fiber b₀ ≤ Y.exists_chart_for_parameter_fiber b)
    (hloc : projective_fiber_condition Y₀ Y g d b₀ b q z a l) :
    complex_specialization ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', complex_specialization ψ (projective_chart_value Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, h_loc_12852, h_loc_18686⟩ := hloc
  have h_mem_502 : (∏ i, z i ^ a i) / projective_chart_value Y₀ g d b₀ l ∈ Y.localRing_1 b q := h_loc_12852
  have h_mem_1055 : ∀ l', projective_chart_value Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.localRing_1 b q := h_loc_18686
  have hmem : ∀ l', projective_chart_value Y₀ g d b₀ l' ∈ Y.localRing_1 b q :=
    fun l' => mem_local_ring_of_mem_chart Y b q (projective_chart_value_fiber hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.localRing_1 b q :=
    prod_mem_local_ring_1 _ fun i _ => pow_mem_local_ring (hz i).1 (a i)
  have uniformizer_ne_zero_1 : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have h_ne_zero_260 : projective_chart_value Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / projective_chart_value Y₀ g d b₀ l * projective_chart_value Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ h_ne_zero_260).symm
    rw [he, complex_specialization_mul ψ h_mem_502 (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : projective_chart_value Y₀ g d b₀ l' = projective_chart_value Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ uniformizer_ne_zero_1).symm
    rw [he, complex_specialization_mul ψ (h_mem_1055 l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem homogeneous_relation_specialization [Algebra k ℂ] [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀)
    (D : PrimitiveElementDerivationData Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_chart_eval_hom Y hy hb
  have exists_det_difference_representation : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.exists_chart_for_parameter_fiber b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, h_loc_16466, h_le_4670⟩ := Ideal.exists_le_maximal _ exists_det_difference_representation
  let q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b) := ⟨I, h_loc_16466.isPrime⟩
  obtain ⟨ψ, hψ⟩ := exists_local_ring_extension Y φ q h_le_4670
  obtain ⟨z, a, l₀, hloc⟩ := hS.exists_chart_denominator_outside_prime b q h_loc_16466
  obtain ⟨auxiliary_matrix_minor, v, hDz, derivation_mem_2, wed_100, -, ht, hreg⟩ :=
    exists_local_coordinate_derivations_1 hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ chart_submodule Y₀ Y g d b₀ b := ht
  have h_loc_13664 : ∀ w ∈ chart_submodule Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRing_1 b q := hreg
  have hz : ∀ i, z i ∈ Y.localRing_1 b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal → complex_specialization ψ t ≠ 0 := by
    intro t even_theta_relations_of_arithmetic_data h
    rw [complex_specialization_eq ψ hψ] at h
    exact even_theta_relations_of_arithmetic_data (h_le_4670 (RingHom.mem_ker.mpr h))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * complex_specialization ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [chart_hom_apply Y hb hφ hF ⟨_, normalized_eval_mem_chart Y b hF⟩ rfl,
      ← complex_specialization_eq ψ hψ]
  have h_loc_12721 : ∀ l, complex_specialization ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := complex_specialization_eq ψ hψ ⟨_, div_coordinate_mem_chart_1 Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := repr_mem_local_ring D b h_loc_13664
  have hQ := basis_functional_mem_local_ring D b ht'
  have hG := normalized_coordinate_mem_local_ring b ht'
  choose h_loc_24011 h_le_2284 real_linear_combination h_lt_1324 using exists_scaled_dual_coordinates D b ht'
  obtain ⟨etale_solution_span_pow, h_le_6537, hR⟩ := exists_scaled_dual_functionals D b h_loc_13664
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => complex_specialization ψ (v.repr (primitive_derivation_polynomial D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => complex_specialization ψ (primitive_derivation_functional D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => complex_specialization ψ (polynomial_value_at (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => complex_specialization ψ (real_linear_combination m i) / complex_specialization ψ (h_loc_24011 m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => complex_specialization ψ (rR m c) / complex_specialization ψ etale_solution_span_pow
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (complex_specialization ψ) (h_lt_1324 m m')
    rw [complex_specialization_sum ψ _ fun i _ =>
      mul_mem_local_ring (mem_local_ring_of_mem_chart Y b q (real_linear_combination m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, complex_specialization ψ ((real_linear_combination m i : K) * v.repr (primitive_derivation_polynomial D b i) m')) /
        complex_specialization ψ (h_loc_24011 m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [complex_specialization_mul ψ (mem_local_ring_of_mem_chart Y b q (real_linear_combination m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (h_le_2284 m))
    · rw [complex_specialization_zero, zero_div]
  · ext m' m
    have h1 := congrArg (complex_specialization ψ) (hrR m m')
    rw [complex_specialization_sum ψ _ fun c _ =>
      mul_mem_local_ring (mem_local_ring_of_mem_chart Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, complex_specialization ψ ((rR m c : K) * primitive_derivation_functional D b c (v m'))) /
        complex_specialization ψ etale_solution_span_pow := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [complex_specialization_mul ψ (mem_local_ring_of_mem_chart Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ h_le_6537)
    · rw [complex_specialization_zero, zero_div]
  · intro i l
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings _ _ (D.indexed_polynomial_eq i l), normalized_sigma_eq_sum D b i l (v := v),
      complex_specialization_sum ψ _ fun m _ => mul_mem_local_ring (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => complex_specialization_mul ψ (hP i m) (hG m l)
  · intro i c
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings _ _ (D.homogeneous_mul_x_pow_identity i c), normalized_theta_eq_sum D b i c (v := v),
      complex_specialization_sum ψ _ fun m _ => mul_mem_local_ring (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => complex_specialization_mul ψ (hP i m) (hQ c m)
  · intro c
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings _ _ (D.homogeneous_degree_identity c), normalized_u_eq_functional D b wed_100 c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [polynomial_value_div_eq_ratio b wed_100 l, h_loc_12721]
  · have hζ : ∀ j, indexed_monomial_value z a j ∈ Y.localRing_1 b q := by
      intro j
      unfold indexed_monomial_value
      split_ifs
      · exact hz j
      · exact one_mem_local_ring
    have height_bihomogeneous_le : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => complex_specialization ψ (indexed_monomial_value z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => complex_specialization ψ (auxiliary_matrix_minor j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [polynomial_value_div_eq_ratio b wed_100 l, h_loc_12721]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [normalized_succ_eq_mul_minor b wed_100 j l, complex_specialization_mul ψ (hζ j)
          (derivation_mem_2 j _ (mem_local_ring_of_mem_chart Y b q (div_coordinate_mem_chart_1 Y b l)))]
    have h_linIndep_14 : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => complex_specialization ψ (auxiliary_matrix_minor j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      linear_independent_cons_of_coord_ne_zero b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, complex_specialization_zero])
        (specialization_minor_monomial ψ hunit hDz derivation_mem_2 hz)
    rw [height_bihomogeneous_le, linear_independent_smul_iff h_linIndep_14, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := specialized_monomial_ne_zero_iff ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have noe_100 := homogeneous_chart_comparison ψ hS.homogeneous (hS.indicator_transform_mono b) hloc
    simp only [ne_eq] at noe_100
    rw [noe_100]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * complex_specialization ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => exists_ad_nilpotent_eigenvector_of_row_pairings _ _ (D.nonzero_family L)
    have h_loc_24996 : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.scalar_action_eq_mul, smul_eq_mul, div_eq_inv_mul]
    have hlo_136 : chart_polynomial_span Y₀ Y g d (b₀ b) b = Submodule.span (Y.exists_chart_for_parameter_fiber b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.polynomial_row_bound b, h_loc_24996]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : projective_chart_value Y₀ g d (b₀ b) l' ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [hlo_136] at hmem
      refine specialization_eq_zero_of_mem_span ψ (fun L => normalized_eval_mem_chart Y b (D.nonzero_family L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b := by
        rw [hlo_136]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, specialization_eq_zero_of_mem_span ψ
        (fun l' => projective_chart_value_fiber hS.homogeneous (hS.indicator_transform_mono b) l') hcon hmem, mul_zero]

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
