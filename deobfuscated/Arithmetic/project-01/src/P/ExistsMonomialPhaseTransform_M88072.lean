import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DotProductSymmetricColumn_M56563
import P.TendstoOfFlatValuationTransfer_M20490

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def rational_residue_condition (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem mem_adjoint_iff_1 {a : auxiliary_index_type (Fin g)} : a ∈ NondegenerateAdjointRepresentation (Fin g) ↔ rational_residue_condition a.1 ∧ rational_residue_condition a.2 := by
  rw [mem_adjoint_iff_lattice_pair]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v wed_100 using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext wed_100)⟩

theorem ne_integer_multiple_of_house_bound (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : rational_residue_condition x) :
    rational_residue_condition (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem rational_vector_condition_add_1 {x y : Fin g → ℚ} (h : rational_residue_condition x) (h' : rational_residue_condition y) : rational_residue_condition (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem rational_vector_condition_sub {x y : Fin g → ℚ} (h : rational_residue_condition x) (h' : rational_residue_condition y) : rational_residue_condition (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem int_cast_matrix_mul_1 {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem cast_mul_eq_one {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← int_cast_matrix_mul_1, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem lattice_condition_mul_vec_iff {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g → ℚ} :
    rational_residue_condition x ↔ rational_residue_condition (A.map Int.cast *ᵥ x) := by
  refine ⟨ne_integer_multiple_of_house_bound A, fun k => ?_⟩
  have := ne_integer_multiple_of_house_bound B k
  rwa [mulVec_mulVec, cast_mul_eq_one h, one_mulVec] at this

theorem real_cast_integer_matrix_mul_vec (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    complex_of_rooted_direction_system (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ complex_of_rooted_direction_system fun i => x i := by
  funext i; simp [complex_of_rooted_direction_system, mulVec, dotProduct]

theorem siegel_of_integral_congruence (s : Adj_101 Ω) {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) :
    Adj_101 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, cast_mul_eq_one h, one_mulVec] using this

theorem theta_unimodular_change {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    exists_aeval_compatible_specialization ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = exists_aeval_compatible_specialization Ω z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold ComplexArithmetic.K.exists_aeval_compatible_specialization
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem theta_norm_integral_congruence {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (a : auxiliary_index_type (Fin g)) : EvenAutomorphicFunctionConditions ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (chain_of_injective_reindexing a) =
      EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : eve_101 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (chain_of_injective_reindexing a) = (U.map Int.cast)ᵀ *ᵥ
      eve_101 Ω (chain_of_injective_reindexing (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [eve_101, chain_of_injective_reindexing, real_cast_integer_matrix_mul_vec]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      cast_mul_eq_one h2, one_mulVec]
  unfold EvenAutomorphicFunctionConditions
  rw [k, theta_unimodular_change h h', dotProduct_mulVec, vecMul_transpose]
  simp only [chain_of_injective_reindexing, real_cast_integer_matrix_mul_vec]

theorem period_bound_congruence (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    Adj_101 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, MonomialPhaseOperator M ∧ integral_field_realization_norm_of_coords r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M (integral_field_realization_norm_of_coords r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨siegel_of_integral_congruence s h, ?_⟩
  obtain ⟨M, m, k⟩ := adjoint_smul_condition d z (fun a : auxiliary_index_type (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [mem_adjoint_iff_1, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul, ← lattice_condition_mul_vec_iff h, ← lattice_condition_mul_vec_iff h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, siegel_of_integral_congruence s h, one_ne_zero, fun a => by
      simp [theta_norm_integral_congruence h h', ex_zero_3]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by simp [theta_norm_integral_congruence h h', ex_zero_3]).trans (one_smul _ _)⟩

theorem quadratic_form_mod_two {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, if_neg q, if_neg (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact if_pos (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (if_neg (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem siegel_add_symmetric_integer (s : Adj_101 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    Adj_101 (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem theta_shift_symmetric {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    exists_aeval_compatible_specialization (Ω + B.map Int.cast) z = exists_aeval_compatible_specialization Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold ComplexArithmetic.K.exists_aeval_compatible_specialization
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := quadratic_form_mod_two b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (ex (_ + (_ + _))), ← ex_even_int k, ← ex_add]
  congr 1
  ring

theorem theta_norm_symmetric_translation {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (a : auxiliary_index_type (Fin g)) :
    EvenAutomorphicFunctionConditions (Ω + B.map Int.cast) (chain_of_injective_reindexing a) = ex ((-(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2) : ℚ) : ℂ) *
      EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : eve_101 Ω (chain_of_injective_reindexing (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) =
      eve_101 (Ω + B.map Int.cast) (chain_of_injective_reindexing a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [eve_101, chain_of_injective_reindexing, complex_of_rooted_direction_system, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_assoc]
  unfold EvenAutomorphicFunctionConditions
  rw [k, theta_shift_symmetric b, ← mul_assoc, ← ex_add, dotProduct_add]
  congr 2
  simp [chain_of_injective_reindexing, complex_of_rooted_direction_system, dotProduct]

theorem theta_integer_translation (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    Adj_101 (Ω + B.map Int.cast) ∧ ∃ M, MonomialPhaseOperator M ∧ integral_field_realization_norm_of_coords r (Ω + B.map Int.cast) = M (integral_field_realization_norm_of_coords r Ω) := by
  refine ⟨siegel_add_symmetric_integer s b, ?_⟩
  obtain ⟨M, m, k⟩ := adjoint_smul_condition d z (fun a : auxiliary_index_type (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [mem_adjoint_iff_1, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := ne_integer_multiple_of_house_bound B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨rational_vector_condition_add_1 h', fun k => by simpa using rational_vector_condition_sub k h'⟩)
    (mem_adjoint_iff_1.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (mem_adjoint_iff_1.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, siegel_add_symmetric_integer s b, one_ne_zero, fun a => by rw [theta_norm_symmetric_translation b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [theta_norm_symmetric_translation b, one_mul]).trans (one_smul _ _)⟩

theorem exists_monomial_phase_transform (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), Adj_101 Ω' ∧ MonomialPhaseOperator M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ integral_field_realization_norm_of_coords r Ω' = c • M (integral_field_realization_norm_of_coords r Ω) := by
  have e : ∀ a : auxiliary_index_type (Fin g), chain_of_injective_reindexing (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i)) =
      (Function.update (chain_of_injective_reindexing a).1 i ((chain_of_injective_reindexing a).2 i), Function.update (chain_of_injective_reindexing a).2 i (-(chain_of_injective_reindexing a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [chain_of_injective_reindexing, q]
  obtain ⟨M, m, k⟩ := adjoint_smul_condition d z (fun a : auxiliary_index_type (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [mem_adjoint_iff_1, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (mem_adjoint_iff_1.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := exists_partial_theta_transform s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, ex_zero_3]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := exists_partial_theta_transform s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, ex_zero_3]⟩

end finite_place_sum.K.DifferentialGeneratingSystem

end
