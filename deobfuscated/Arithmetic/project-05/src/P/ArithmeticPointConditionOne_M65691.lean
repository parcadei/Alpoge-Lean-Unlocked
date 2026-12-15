module
public import P.TotalDegreePderivLeOfLeSucc_M23340

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField

namespace GeneratedField

section Siegel_1
variable {X s : ℕ}

theorem arithmetic_point_condition_mono (h_loc_23420 : arithmetic_point_stability) (hX : 2 ≤ X) {a c : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (hac : a ≤ c) :
    arithmetic_point_condition X c y := (h_loc_23420 s X a c y y hX).1 h hac

theorem arithmetic_point_mul_1 (h_loc_23420 : arithmetic_point_stability) (hX : 2 ≤ X) {a c : ℕ} {y y' : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y)
    (h' : arithmetic_point_condition X c y') : arithmetic_point_condition X (a + c) (y * y') := (h_loc_23420 s X a c y y' hX).2.2.2.1 h h'

theorem arithmetic_point_condition_one : arithmetic_point_condition X 0 (1 : integral_coordinate_family_1 s) := by
  unfold arithmetic_point_condition
  intro χ r _ _
  simp

theorem arithmetic_point_pow_1 (h_loc_23420 : arithmetic_point_stability) (hX : 2 ≤ X) {a : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (n : ℕ) :
    arithmetic_point_condition X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using arithmetic_point_condition_one
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact arithmetic_point_mul_1 h_loc_23420 hX ih h

theorem arithmetic_point_condition_prod (h_loc_23420 : arithmetic_point_stability) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → integral_coordinate_family_1 s)
    (h : ∀ i ∈ S, arithmetic_point_condition X a (f i)) : arithmetic_point_condition X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using arithmetic_point_condition_one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact arithmetic_point_mul_1 h_loc_23420 hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem projective_point_field_condition_mono_1 {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X a P) (hac : a ≤ c) :
    projective_point_field_condition X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def adjoin_bound (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def adjoin_generator_bound (b : ℕ) : ℕ := b * b + (b + 1) * adjoin_bound b * b

def adjoin_generator_bound_add_self (b : ℕ) : ℕ := adjoin_generator_bound b + b

def augmented_adjoin_degree_bound (b : ℕ) : ℕ := 3 * (b + 1) * adjoin_bound b + adjoin_generator_bound_add_self b

def adjoin_degree_square_add_bound (b : ℕ) : ℕ := augmented_adjoin_degree_bound b * augmented_adjoin_degree_bound b + augmented_adjoin_degree_bound b

theorem card_le_twice_card_filter {b : ℕ} (qua_113 : s ≤ b) :
    2 * ((b + 1) * (adjoin_generator_bound_add_self b + 1) ^ s) ≤ (adjoin_bound b + 1) ^ (s + 1) := by
  have hD : adjoin_generator_bound_add_self b + 1 ≤ (b + 1) ^ 2 * (adjoin_bound b + 1) := by
    have h : (b + 1) ^ 2 * (adjoin_bound b + 1) = adjoin_generator_bound_add_self b + 1 + ((b + 1) * adjoin_bound b + b) := by
      unfold adjoin_generator_bound_add_self adjoin_generator_bound
      ring
    omega
  have hM : adjoin_bound b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold adjoin_bound
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) qua_113
  calc 2 * ((b + 1) * (adjoin_generator_bound_add_self b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (adjoin_bound b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (adjoin_bound b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (adjoin_bound b + 1) ^ s := by gcongr
    _ = adjoin_bound b * (adjoin_bound b + 1) ^ s := by rw [hM]
    _ ≤ (adjoin_bound b + 1) * (adjoin_bound b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (adjoin_bound b + 1) ^ (s + 1) := by ring

theorem power_bound_le_mul {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem minpoly_degree_bound (h_loc_23420 : arithmetic_point_stability) (hHK : integral_extension_condition_8) (h_loc_13571 : integral_extension_condition_61)
    {b : ℕ} {Θ : integral_coordinate_family_1 s} (v : Option (Fin s) → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) (hX : 2 ≤ X) (qua_113 : s ≤ b)
    (hΘ : arithmetic_point_condition X b Θ) (exists_weighted_homogeneous_monic_relation : (minpoly (integral_parameter_space s) Θ).natDegree ≤ b) (wed_100 : ∀ o, IsFractionFieldImage X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ projective_point_field_condition X (augmented_adjoin_degree_bound b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (extension_index_2 s) (Θ : integral_index_type s) := Θ.2.tower_top
  haveI : FiniteDimensional (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ := adjoin.finiteDimensional hint
  have h_loc_12274 : IsIntegral (integral_parameter_space s) Θ := Algebra.IsIntegral.isIntegral Θ
  have h_loc_23264 : (minpoly (extension_index_2 s) (Θ : integral_index_type s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (extension_index_2 s) (Θ : integral_index_type s)
      ((minpoly.monic h_loc_12274).map (algebraMap (integral_parameter_space s) (extension_index_2 s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic h_loc_12274).natDegree_map]
      exact exists_weighted_homogeneous_monic_relation
  have h_loc_18300 : Module.finrank (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ≤ b := (adjoin.finrank hint).trans_le h_loc_23264
  have h_loc_19580 : (Θ : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ := mem_adjoin_simple_self (extension_index_2 s) (Θ : integral_index_type s)
  simp only [IsFractionFieldImage] at wed_100
  choose y z hlo_123 hlo_158 h_loc_3987 h_mem_2001 h_loc_8439 hyz using wed_100
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (adjoin_bound b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (adjoin_bound b - a o) : integral_coordinate_family_1 s) : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem h_loc_19580 _) (prod_mem fun o _ => mul_mem (pow_mem (hlo_123 o) _) (pow_mem (hlo_158 o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (adjoin_bound b + 1)),
      arithmetic_point_condition X (adjoin_generator_bound b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (adjoin_bound b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        arithmetic_point_condition X (adjoin_bound b * b) (y o ^ (a o : ℕ) * z o ^ (adjoin_bound b - a o)) := by
      intro o _
      have h := arithmetic_point_mul_1 h_loc_23420 hX (arithmetic_point_pow_1 h_loc_23420 hX (h_loc_3987 o) (a o : ℕ))
        (arithmetic_point_pow_1 h_loc_23420 hX (h_mem_2001 o) (adjoin_bound b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := arithmetic_point_mul_1 h_loc_23420 hX (arithmetic_point_pow_1 h_loc_23420 hX hΘ (k : ℕ)) (arithmetic_point_condition_prod h_loc_23420 hX Finset.univ _ hfac)
    refine arithmetic_point_condition_mono h_loc_23420 hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (adjoin_bound b * b) ≤ (b + 1) * (adjoin_bound b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (adjoin_bound b * b) ≤ b * b + (b + 1) * (adjoin_bound b * b) := Nat.add_le_add h1 h2
      _ = adjoin_generator_bound b := by unfold adjoin_generator_bound; ring
  have trace_bound_of_entry_bounds : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (adjoin_bound b + 1)), ∃ P : integral_parameter_space s,
      algebraMap (integral_parameter_space s) (extension_index_2 s) P = Algebra.trace (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ⟨_, hwK k a⟩ ∧
        arithmetic_point_condition X (adjoin_generator_bound b + b) (restrict_derivation_to_int P) :=
    fun k a => (h_loc_13571 X (adjoin_generator_bound b) b s (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ _ (hwK k a) hX h_loc_18300 (hwH k a)).2.2.1
  choose P h_loc_12945 h_loc_14008 using trace_bound_of_entry_bounds
  have hPc : ∀ k a, (P k a).totalDegree ≤ adjoin_generator_bound_add_self b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ adjoin_generator_bound_add_self b :=
    fun k a => ⟨(hHK X (adjoin_generator_bound b + b) s (P k a) hX (h_loc_14008 k a)).1,
      (hHK X (adjoin_generator_bound b + b) s (P k a) hX (h_loc_14008 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (adjoin_generator_bound_add_self b + 1))) (Option (Fin s) → Fin (adjoin_bound b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (adjoin_generator_bound_add_self b + 1))) =
      (b + 1) * (adjoin_generator_bound_add_self b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (adjoin_bound b + 1)) = (adjoin_bound b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := card_le_twice_card_filter (s := s) qua_113
  have hpos : 0 < (b + 1) * (adjoin_generator_bound_add_self b + 1) ^ s := by positivity
  obtain ⟨t, exc_101, h_loc_14065, height_comparison_of_auxiliary_hypotheses⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ adjoin_generator_bound_add_self b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have h_loc_17188 := power_bound_le_mul (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) height_comparison_of_auxiliary_hypotheses
  rw [hcols] at h_loc_17188
  have denominator_mul_height_le_prod : ∀ a, (t a).natAbs ≤ (adjoin_bound b + 1) ^ (s + 1) * X ^ adjoin_generator_bound_add_self b := by
    intro a
    have h := (norm_le_pi_norm t a).trans h_loc_17188
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, h_arg_2133⟩ : ∃ ex : (Option (Fin s) → Fin (adjoin_bound b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [h_arg_2133] at h'
    exact Fin.ext h'
  obtain ⟨P₀, h_arg_3693⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [h_arg_3693, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [h_arg_3693, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 exc_101
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have h_loc_14742 : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * adjoin_bound b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [h_arg_2133]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), adjoin_bound b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * adjoin_bound b := by simp
      _ ≤ (b + 1) * adjoin_bound b := Nat.mul_le_mul_right _ (by omega)
  have h_loc_17362 : P₀.totalDegree ≤ (b + 1) * adjoin_bound b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact h_loc_14742 a
  have level_ne_one : coefficient_height P₀ ≤ ∑ a, (t a).natAbs := by
    unfold coefficient_height
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have h_loc_18716 : projective_point_field_condition X (augmented_adjoin_degree_bound b) P₀ := by
    have h3 : 3 * (b + 1) * adjoin_bound b = (b + 1) * adjoin_bound b + 2 * ((b + 1) * adjoin_bound b) := by ring
    refine ⟨h_loc_17362.trans (by unfold augmented_adjoin_degree_bound; omega), ?_⟩
    have analytic_differentiability_14 : adjoin_bound b + 1 ≤ X ^ adjoin_bound b := succ_le_pow_of_two_le_1 hX _
    have hcard : (adjoin_bound b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * adjoin_bound b) := by
      calc (adjoin_bound b + 1) ^ (s + 1) ≤ (X ^ adjoin_bound b) ^ (s + 1) := Nat.pow_le_pow_left analytic_differentiability_14 _
        _ = X ^ ((s + 1) * adjoin_bound b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * adjoin_bound b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc coefficient_height P₀ ≤ ∑ a, (t a).natAbs := level_ne_one
      _ ≤ ∑ _a : Option (Fin s) → Fin (adjoin_bound b + 1), (adjoin_bound b + 1) ^ (s + 1) * X ^ adjoin_generator_bound_add_self b :=
          Finset.sum_le_sum fun a _ => denominator_mul_height_le_prod a
      _ = (adjoin_bound b + 1) ^ (s + 1) * ((adjoin_bound b + 1) ^ (s + 1) * X ^ adjoin_generator_bound_add_self b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * adjoin_bound b) * (X ^ ((b + 1) * adjoin_bound b) * X ^ adjoin_generator_bound_add_self b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * adjoin_bound b) + adjoin_generator_bound_add_self b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ augmented_adjoin_degree_bound b := Nat.pow_le_pow_right (by omega) (by unfold augmented_adjoin_degree_bound; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯, ∀ o, ((y' o : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) : integral_index_type s) = y o :=
    ⟨fun o => ⟨y o, hlo_123 o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯, ∀ o, ((z' o : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) : integral_index_type s) = z o :=
    ⟨fun o => ⟨z o, hlo_158 o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, h_cont_15⟩ : ∃ θ : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯, θ = AdjoinSimple.gen (extension_index_2 s) (Θ : integral_index_type s) ∧ (θ : integral_index_type s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', h_cont_15]
    rfl
  have h_loc_11782 : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : integral_parameter_space s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ adjoin_generator_bound_add_self b
    · have height_bihomogeneous_le := congrFun h_loc_14065 (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at height_bihomogeneous_le
      rw [← height_bihomogeneous_le]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := exponent_le_total_weight m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have h_loc_11143 : ∀ k : Fin (b + 1), Algebra.trace (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have h_loc_5629 : ∀ a, θ ^ (k : ℕ) * ((t a : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o)) =
        t a • (⟨_, hwK k a⟩ : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [h_loc_5629, map_sum, map_zsmul, ← h_loc_12945]
    have h := congrArg (algebraMap (integral_parameter_space s) (extension_index_2 s)) (h_loc_11782 k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o)) = 0 := by
    have coefficient_linear_map_3 : Algebra.traceForm (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
        (∑ a, (t a : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact h_loc_11143 ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
    have hz : ∀ n, Algebra.traceForm (extension_index_2 s) (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
        (∑ a, (t a : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o)) n = 0 :=
      fun n => by rw [coefficient_linear_map_3]; rfl
    exact hnd.1 _ hz
  have h_loc_12225 : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have h_ne_zero_822 : ∀ o, z' o ≠ 0 := by
    intro o h
    apply h_loc_8439 o
    have h' : ((z' o : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) : integral_index_type s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ adjoin_bound b =
      ∑ a, (t a : (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (adjoin_bound b - a o) := by
    rw [h_arg_3693, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [h_arg_2133, ← h_loc_12225 o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have height_bound_prod : ∏ o, z' o ^ adjoin_bound b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h_ne_zero_822 o)
  exact ⟨P₀, hP₀, h_loc_18716, (mul_eq_zero.1 (hrel.trans hE)).resolve_right height_bound_prod⟩

end Siegel_1

end GeneratedField

open GeneratedField in
theorem uniform_intermediate_field_condition_holds : uniform_intermediate_field_condition_2 := by
  intro h_loc_23420 _ hHK h_loc_13571 projective_scalar_extension
  refine ⟨adjoin_degree_square_add_bound, fun G _ hG X b s Θ 𝒟 v j hX qua_113 hΘ exists_weighted_homogeneous_monic_relation wed_100 h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, h_mem_1051⟩ := minpoly_degree_bound h_loc_23420 hHK h_loc_13571 v hX qua_113 hΘ exists_weighted_homogeneous_monic_relation wed_100
  obtain ⟨P, hPs, h_loc_14282, hn, hj⟩ := derivation_det_comparison projective_scalar_extension 𝒟.D v j h1 h2 hX P₀ hP₀ hs h_mem_1051
  exact ⟨P, projective_point_field_condition_mono_1 hX hPs (hG b), h_loc_14282, hn, hj⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
