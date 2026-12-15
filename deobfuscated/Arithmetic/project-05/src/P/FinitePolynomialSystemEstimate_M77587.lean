module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.RationalValues_1

namespace valuation_tower_compatibility_4

open Polynomial

theorem trace_dual_embedding_orthogonality (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem finite_conjugates_of_integral_tuple {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← trace_dual_embedding_orthogonality]
  exact MvPolynomial.le_totalDegree hm

theorem eval_binary_eq_sum (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem eval_affine_bivariate {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := eval_binary_eq_sum f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (finite_conjugates_of_integral_tuple hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eval_binary_eq_sum]

theorem not_injective_of_total_degree_le_one {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [eval_affine_bivariate hf b (-a), eval_affine_bivariate hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def exists_branched_fibers_and_pullback (c : ℚ) : BinaryPolynomial_1 := C X + C (C c) * X

theorem pullback_nat_degree_le_one (c : ℚ) : (exists_branched_fibers_and_pullback c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem shear_coeff_one (c : ℚ) : (exists_branched_fibers_and_pullback c).coeff 1 = C c := by
  simp [exists_branched_fibers_and_pullback]

def binary_specialization (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : BinaryPolynomial_1 :=
  MvPolynomial.eval₂ (C.comp C) ![exists_branched_fibers_and_pullback c, X] f

theorem eval_eval_shear (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (binary_specialization f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, binary_specialization, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [exists_branched_fibers_and_pullback]

theorem binary_pullback_eq_sum (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    binary_specialization f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (exists_branched_fibers_and_pullback c ^ m 0 * X ^ m 1) := by
  simp [binary_specialization, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem pullback_monomial_degree_le (c a : ℚ) (i j : ℕ) :
    (C (C a) * (exists_branched_fibers_and_pullback c ^ i * X ^ j) : BinaryPolynomial_1).natDegree ≤ i + j := by
  calc (C (C a) * (exists_branched_fibers_and_pullback c ^ i * X ^ j) : BinaryPolynomial_1).natDegree ≤ (exists_branched_fibers_and_pullback c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (exists_branched_fibers_and_pullback c ^ i).natDegree + (X ^ j : BinaryPolynomial_1).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (pullback_nat_degree_le_one c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem top_coeff_chart_transform_monomial (c a : ℚ) (i j : ℕ) :
    (C (C a) * (exists_branched_fibers_and_pullback c ^ i * X ^ j) : BinaryPolynomial_1).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (pullback_nat_degree_le_one c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, shear_coeff_one, map_mul, map_pow]

def binary_polynomial_specialization_1 (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem nat_degree_shear_le_total_degree (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (binary_specialization f c).natDegree ≤ f.totalDegree := by
  rw [binary_pullback_eq_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (pullback_monomial_degree_le c _ _ _).trans (finite_conjugates_of_integral_tuple hm)

theorem shear_top_coeff (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (binary_specialization f c).coeff f.totalDegree = C ((binary_polynomial_specialization_1 f).eval c) := by
  rw [binary_pullback_eq_sum, finsetSum_coeff, binary_polynomial_specialization_1, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, top_coeff_chart_transform_monomial]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((pullback_monomial_degree_le c _ _ _).trans_lt
      (lt_of_le_of_ne (finite_conjugates_of_integral_tuple hm) h))]
    simp

theorem top_form_specialization_ne_zero {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : binary_polynomial_specialization_1 f ≠ 0 := by
  have eva_108 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support eva_108 fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← trace_dual_embedding_orthogonality, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [binary_polynomial_specialization_1, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h_loc_23187
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem rational_shear_bijective (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end valuation_tower_compatibility_4

open Polynomial valuation_tower_compatibility_4 in
theorem finite_polynomial_system_estimate : valuation_tower_compatibility_4 := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact not_injective_of_total_degree_le_one (by omega) hf.1
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hd
  have szp_100 : ¬ ∀ r, (binary_polynomial_specialization_1 f).eval r = 0 := fun h =>
    top_form_specialization_ne_zero eq_zero_of_rat_mul_integral (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 szp_100
  set e := (binary_polynomial_specialization_1 f).eval c
  have hcoeff : (C (C e⁻¹) * binary_specialization f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, shear_top_coeff, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have exists_weighted_homogeneous_monic_relation : (C (C e⁻¹) * binary_specialization f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (nat_degree_shear_le_total_degree f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * binary_specialization f c, ?_, exists_weighted_homogeneous_monic_relation ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, exists_weighted_homogeneous_monic_relation, hcoeff]
  · have h : ev (C (C e⁻¹) * binary_specialization f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, eval_eval_shear]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (rational_shear_bijective c))

end w_arith.Deduction_1.RationalValues_1
