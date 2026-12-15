import P.NormalizedLogHeightComp_M44166
import P.NsmulInvSmul_M60240

section

open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : padic_galois_group}
  [NumberField M] {E : ℚ → rational_alg_closure} {θ : matrix_parameter_space n →
    rational_alg_closure} {Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)}
  {θ' : matrix_parameter_space n' → rational_alg_closure} {Φ' : number_field_extension_data_1 M →* AddMonoid.End
    (matrix_parameter_space n' ⧸ prime_matrix_lattice n')} {e : rational_alg_closure →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem geometric_differential_smul_1 (k : ℕ) (a : matrix_parameter_space n) :
    geometric_differential (k • a) = (k : ℝ) • geometric_differential a := by ext <;> simp [geometric_differential]

omit [DecidableEq n'] [Fintype n'] in
theorem exists_linear_map_geometric_differential (φ : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n') :
    ∃ T : period_coordinate_space n →L[ℝ] period_coordinate_space n', ∀ a, T (geometric_differential a) = geometric_differential (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => geometric_differential (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' geometric_differential geometric_differential_add).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' geometric_differential geometric_differential_add).toRatLinearMap.comp φ) fun i => by
      have : geometric_differential (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [geometric_differential, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (geometric_differential (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem theta_double_period (h : is_period_matrix Ω) (l : (n → ℤ) × (n → ℤ)) :
    stable_of_integral_pairing 1 ((2 : ℝ) • period_lattice_vector l) (theta_value_1 Ω) = theta_value_1 Ω := by
  have := h.theta_parity_transformation ((2 : ℤ) • l)
  rw [period_lattice_vector_zsmul, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem theta_pairing_translation_invariance (h : is_period_matrix Ω) {u l : matrix_parameter_space n}
    (hu : 2 • u ∈ prime_matrix_lattice n) (hl : l ∈ prime_matrix_lattice n) :
    stable_of_integral_pairing 1 (geometric_differential (2 • l)) (stable_of_integral_pairing 1 (geometric_differential u) (theta_value_1 Ω)) =
      stable_of_integral_pairing 1 (geometric_differential u) (theta_value_1 Ω) := by
  obtain ⟨z, hz⟩ := lattice_pairing_integral_1 hu hl
  obtain ⟨x, hx⟩ := mem_period_kernel_iff.1 hl
  have := phase_translate_comp 1 (geometric_differential u) (geometric_differential (2 • l)) (theta_value_1 Ω)
  rw [geometric_differential_smul_1 2 l, hx, Nat.cast_ofNat,
    theta_double_period h] at this
  rw [phase_translate_comp, geometric_differential_smul_1 2 l, hx, Nat.cast_ofNat, this,
    add_comm, real_pairing_skew_2 (geometric_differential u)]
  congr 1
  refine complex_phase_eq_of_even_shift_1 z ?_
  rw [← hx, real_pairing_smul_left_1, real_pairing_skew_2, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← geometric_pairing_eq, geometric_differential_smul_1, real_pairing_smul_left_1]
  push_cast
  ring

theorem exists_period_transformation_family (h : PeriodPairingDecomposition Ω Ω' φ N) (h_mem_2487 : is_period_matrix Ω)
    (h_loc_12475 : is_period_matrix Ω') : ∃ T : ι → period_coordinate_space n → period_coordinate_space n',
    (∀ i a, T i (geometric_differential a) = geometric_differential (φ i a)) ∧ ∀ u : ι → matrix_parameter_space n',
      (∀ i, 2 • u i ∈ prime_matrix_lattice n') →
      period_transformation_law Ω 1 (fun a => ∏ i, stable_of_integral_pairing 1 (geometric_differential (u i)) (theta_value_1 Ω')
        (T i a)) ∧ ∀ l, stable_of_integral_pairing 1 (((2 * N : ℕ) : ℝ) • period_lattice_vector l)
        (fun a => ∏ i, stable_of_integral_pairing 1 (geometric_differential (u i)) (theta_value_1 Ω') (T i a)) = fun a => ∏ i,
          stable_of_integral_pairing 1 (geometric_differential (u i)) (theta_value_1 Ω') (T i a) := by
  choose T hT using fun i => exists_linear_map_geometric_differential (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, real_pairing (T i x) (T i y) = real_pairing x y :=
    fun x y => dense_range_geometric_differential.induction_on₂
    (p := fun x y => ∑ i, real_pairing (T i x) (T i y) = real_pairing x y)
    (isClosed_eq (by unfold real_pairing; fun_prop) (by
      unfold real_pairing; fun_prop)) (fun a b => by
      simp only [hT, geometric_pairing_eq]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨period_transformation_law.witt_filtration_finset_prod h_mem_2487 (l := fun _ => 1) (fun _ =>
    h_loc_12475)
    (fun _ => h_loc_12475.period_matrix_level_one.stable_of_integral_pairing h_loc_12475 _) (fun i =>
      (T i).toLinearMap) A (fun i x => dense_range_geometric_differential.induction_on
      (p := fun x => period_vector Ω' (T i x) = A i *ᵥ period_vector Ω x) x
      (isClosed_eq (by unfold period_vector complexify_vector_1; fun_prop) (by
        unfold period_vector complexify_vector_1; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := exists_differential_of_admissible_periods (period_lattice_vector_condition l)
  have tez_100 := mem_period_kernel_iff.2 ⟨l, hw⟩
  rw [stable_of_integral_pairing, ← s, ← hw, ← geometric_differential_smul_1, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, complex_phase (∑ i, f i) = ∏ i, complex_phase (f i) from fun f => by
      rw [complex_phase, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (theta_pairing_translation_invariance h_loc_12475 (hu i) (h.den i w tez_100)) _

noncomputable def algebraic_matrix_pairing (E : ℚ → rational_alg_closure) (θ : matrix_parameter_space n →
    rational_alg_closure) (b a : matrix_parameter_space n) : rational_alg_closure := E (matrix_parameter_pairing b a) * θ (a + b)

omit [DecidableEq n] in
theorem theta_realization_pairing_stable (k : ComplexThetaRealization e Ω c E θ) (b a : matrix_parameter_space n) :
    stable_of_integral_pairing 1 (geometric_differential b) (theta_value_1 Ω) (geometric_differential a) = c * e
      (algebraic_matrix_pairing E θ b a) := by
  rw [stable_of_integral_pairing, ← geometric_differential_add, k.exists_rational_intertwiner_of_weight_vanishing, algebraic_matrix_pairing, map_mul, k.ex,
    geometric_pairing_eq, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem theta_period_value_half_argument (k : ComplexThetaRealization e Ω c E θ) (a : matrix_parameter_space n)
    (b : paired_residue_indices n 2) :
    theta_period_value 2 Ω (geometric_differential ((2 : ℚ)⁻¹ • a)) b = c * e (algebraic_matrix_pairing E θ
      (matrix_parameter_of_residues b) a) := by
  rw [theta_period_value, ← geometric_differential_smul_1, ← geometric_differential_of_residues,
    theta_realization_pairing_stable k, two_nsmul, ← add_smul]
  norm_num

theorem exists_nonzero_residue_sum (k : ComplexThetaRealization e Ω c E θ) (a : matrix_parameter_space n) :
    ∃ b : paired_residue_indices n 2, c * e (algebraic_matrix_pairing E θ (matrix_parameter_of_residues b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.theta_period_value_ne_zero even_two two_ne_zero _)).imp fun b h =>
    theta_period_value_half_argument k a b ▸ h

theorem PeriodPairingDecomposition.theta_value_residue_sum (h : PeriodPairingDecomposition Ω Ω' φ N) (h_mem_2487 : is_period_matrix Ω)
    (k' : ComplexThetaRealization e Ω' c' E θ') :
    ∃ (y : matrix_parameter_space n) (u : matrix_parameter_space n') (d : ℂ), (2 * N) • y ∈ prime_matrix_lattice n ∧
      2 • u ∈ prime_matrix_lattice n' ∧
      ∀ a, theta_value_1 Ω (geometric_differential a) = d * e (∑ b : paired_residue_indices n (2 * N),
        let x := (2 * N) • matrix_parameter_of_residues b
        E (x.1 ⬝ᵥ x.2 + matrix_parameter_pairing x a + matrix_parameter_pairing y (a + x)) *
          ∏ i, E (matrix_parameter_pairing u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := exists_period_transformation_family h h_mem_2487 k'.sg
  obtain ⟨β, hβ⟩ := exists_nonzero_residue_sum k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => matrix_parameter_of_residues β) fun i => nsmul_residue_mem_lattice two_ne_zero _
  have v : ∀ a, ∏ i, stable_of_integral_pairing 1 (geometric_differential (matrix_parameter_of_residues β)) (theta_value_1 Ω')
    (T i (geometric_differential a)) =
      c' ^ Fintype.card ι * e (∏ i, algebraic_matrix_pairing E θ' (matrix_parameter_of_residues β) (φ i a)) :=
        fun a => by
    simp only [t1, theta_realization_pairing_stable k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, stable_of_integral_pairing 1 (geometric_differential (matrix_parameter_of_residues β)) (theta_value_1 Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (geometric_differential a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using period_function_eq_smul_theta h_mem_2487 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (sum_residue_action (m := 2 * N) (F := F)) (geometric_differential 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-matrix_parameter_of_residues b, matrix_parameter_of_residues β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (nsmul_residue_mem_lattice N2
      b), nsmul_residue_mem_lattice two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (geometric_differential (a - matrix_parameter_of_residues b))
  rw [Pi.smul_apply, stable_of_integral_pairing, ← geometric_differential_of_residues, ← geometric_differential_add,
    sub_add_cancel, geometric_pairing_eq, smul_eq_mul, residue_action_on_period_function,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (complex_phase_ne_zero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : period_lattice_vector (integer_series_to_laurent x) = geometric_differential ((2 * N) • matrix_parameter_of_residues x) := by
    rw [geometric_differential_smul_1, geometric_differential_of_residues,
      residue_vector_eq_inv_smul_period, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((integer_series_to_laurent x).1 ⬝ᵥ (integer_series_to_laurent x).2 : ℤ) : ℂ) =
      (((2 * N) • matrix_parameter_of_residues x).1 ⬝ᵥ ((2 * N) • matrix_parameter_of_residues x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • matrix_parameter_of_residues x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [integer_series_to_laurent, dotProduct]
  simp only [Pi.smul_apply, period_translate, stable_of_integral_pairing, smul_eq_mul, e₁, e₂,
    ← geometric_differential_of_residues, ← geometric_differential_add, geometric_pairing_eq, v]
  generalize (2 * N) • matrix_parameter_of_residues x = w, matrix_parameter_of_residues b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← complex_phase_add, ← complex_phase_add, mul_left_comm (c' ^ _), ← mul_assoc (complex_phase _) (complex_phase _),
      ← complex_phase_add]
  congr 2
  simp only [matrix_parameter_pairing, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section

open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.arithmetic_error_bound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : padic_galois_group} [NumberField M] {e : integral_ring →+* ℂ} {ε : ℚ →
    integral_ring}
section
variable (q : n ≃ n')

def period_coordinate_restriction (a : period_coordinate_space n') : period_coordinate_space n := (a.1 ∘ q, a.2 ∘ q)

def matrix_parameter_map : matrix_parameter_space n' →ₗ[ℚ] matrix_parameter_space n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem period_transport_apply_symm (a : period_coordinate_space n) : period_coordinate_restriction q (period_coordinate_restriction q.symm a) = a := by
  ext <;> simp [period_coordinate_restriction]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem matrix_parameter_map_apply_symm (a : matrix_parameter_space n) :
    matrix_parameter_map q (matrix_parameter_map q.symm a) = a := by ext <;> simp [matrix_parameter_map]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem matrix_parameter_mem_lattice {a : matrix_parameter_space n'} (h : a ∈ prime_matrix_lattice n') :
    matrix_parameter_map q a ∈ prime_matrix_lattice n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem real_pairing_reindex (a b : period_coordinate_space n') :
    real_pairing (period_coordinate_restriction q a) (period_coordinate_restriction q b) = real_pairing a b := by
  simp only [real_pairing, period_coordinate_restriction, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem pairing_matrix_parameter_map (a b : matrix_parameter_space n') :
    matrix_parameter_pairing (matrix_parameter_map q a) (matrix_parameter_map q b) = matrix_parameter_pairing a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_mul_vec_reindex (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem period_vector_submatrix (Ω : Matrix n' n' ℂ) (a : period_coordinate_space n') :
    period_vector (Ω.submatrix q q) (period_coordinate_restriction q a) = period_vector Ω a ∘ q :=
  congrArg (· + complexify_vector_1 a.2 ∘ q) (submatrix_mul_vec_reindex q Ω (complexify_vector_1 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem period_dot_product_reindex (Ω : Matrix n' n' ℂ) (a : period_coordinate_space n') :
    complexify_vector_1 (period_coordinate_restriction q a).1 ⬝ᵥ period_vector (Ω.submatrix q q)
      (period_coordinate_restriction q a) = complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a := by
  rw [period_vector_submatrix]
  exact comp_equiv_dotProduct_comp_equiv (complexify_vector_1 a.1) (period_vector Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem theta_value_reindex (Ω : Matrix n' n' ℂ) (a : period_coordinate_space n') :
    theta_value_1 (Ω.submatrix q q) (period_coordinate_restriction q a) = theta_value_1 Ω a := by
  rw [theta_value_1, theta_value_1, period_dot_product_reindex, period_vector_submatrix]
  congr 1
  unfold riemann_theta
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg complex_phase ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (period_vector Ω a ∘ q)) (submatrix_mul_vec_reindex q Ω fun i => (l i : ℂ))

theorem is_period_matrix_submatrix (h : is_period_matrix Ω') : is_period_matrix (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem period_condition_reindex_1 {F : period_coordinate_space n' →
    ℂ} (h : period_function_condition_3 Ω' (prime_matrix_lattice n') F) :
    period_function_condition_3 (Ω'.submatrix q q) (prime_matrix_lattice n) fun a => F (period_coordinate_restriction q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = period_coordinate_restriction q x := ⟨_, (period_transport_apply_symm q a).symm⟩
    have := period_transport_apply_symm q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, period_dot_product_reindex, f2]
    rw [period_vector_submatrix]
    congr 2
    funext i
    simp
  · refine (s _ (matrix_parameter_mem_lattice q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (period_coordinate_restriction q.symm a)
    simp only [stable_of_integral_pairing, Pi.smul_apply] at this ⊢
    rw [← this, ← real_pairing_reindex q.symm]
    rfl

end

theorem exists_theta_value_galois_action (h : is_period_matrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, is_period_matrix Ω' ∧ period_function_condition_3 Ω' (prime_matrix_lattice n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n, (∀ l ∈ prime_matrix_lattice n, U l ∈ prime_matrix_lattice n) ∧ ∀ a,
      N • a ∈ prime_matrix_lattice n →
      σ (theta_value_1 Ω (geometric_differential a)) = F (geometric_differential (U a)) ∧
        ∀ b, N • b ∈ prime_matrix_lattice n →
          σ (complex_phase (matrix_parameter_pairing a b : ℚ)) = complex_phase (matrix_parameter_pairing (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    TorsionPhasePermutation.exists_conjugate_period_matrix (is_period_matrix_submatrix q.symm h) σ
  refine ⟨_, _, is_period_matrix_submatrix q s, period_condition_reindex_1 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := k N hN
  have m : ∀ a, N • a ∈ prime_matrix_lattice n → N • matrix_parameter_map q.symm a ∈ prime_matrix_lattice _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact matrix_parameter_mem_lattice _ ha
  refine ⟨matrix_parameter_map q ∘ₗ U ∘ₗ matrix_parameter_map q.symm, fun l hl =>
    matrix_parameter_mem_lattice _ (u1 _ (matrix_parameter_mem_lattice _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← theta_value_reindex q.symm]
    refine (mem_subfield_of_algebraic_sequence _ (m a ha)).1.trans (congrArg F ?_)
    exact (period_transport_apply_symm q.symm _).symm
  · rw [← pairing_matrix_parameter_map q.symm, (mem_subfield_of_algebraic_sequence _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, pairing_matrix_parameter_map]

theorem theta_action_of_fixed_torsion {c : ℂ} {θ : matrix_parameter_space n →
    integral_ring} {Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)}
    (h : ComplexThetaRealization e Ω c ε θ) (k : MatrixQuotientActionLaw ε θ Φ)
    (u : ∃ m, ∀ g : number_field_extension_data_1 M, galois_level_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicPeriodLaws ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (exists_nonzero_residue_sum h 0).choose_spec
  refine ⟨fun r hr => EvenMatrixThetaRelations.matrix_bound_of_split_map e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.exists_rational_intertwiner_of_weight_vanishing] using even_theta_relations h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable integral_ring := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ integral_ring := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ integral_ring).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_aut_mapping_embeddings e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ := exists_theta_value_galois_action h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (map_ring_bifiltration_exp_mul_exp N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end
