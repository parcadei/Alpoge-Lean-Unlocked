module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField
namespace IntermediateFieldAdjunction

variable {s : ℕ}

theorem arithmetic_point_zero (X b : ℕ) : arithmetic_point_condition X b (0 : integral_coordinate_family_1 s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem arithmetic_point_condition_one {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : arithmetic_point_condition X b (1 : integral_coordinate_family_1 s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem arithmetic_point_condition_sum_1 (hH : arithmetic_point_stability) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → integral_coordinate_family_1 s)
    (hf : ∀ i < n, arithmetic_point_condition X h (f i)) : arithmetic_point_condition X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using arithmetic_point_zero X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem arithmetic_point_pow (hH : arithmetic_point_stability) {X b : ℕ} (hX : 2 ≤ X) {y : integral_coordinate_family_1 s} (hy : arithmetic_point_condition X b y) (k : ℕ) :
    arithmetic_point_condition X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using arithmetic_point_condition_one (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem minpoly_div_coeff_size_bound (hH : arithmetic_point_stability) {X a b : ℕ} (hX : 2 ≤ X) {Θ : integral_coordinate_family_1 s}
    (hΘ : arithmetic_point_condition X b Θ) (hw : ∀ k, projective_point_field_condition X a ((minpoly (integral_parameter_space s) Θ).coeff k)) (i : ℕ) :
    arithmetic_point_condition X ((minpoly (integral_parameter_space s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (integral_parameter_space s) Θ).coeff i) := by
  have hint : IsIntegral (integral_parameter_space s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (integral_parameter_space s) Θ).natDegree ≤ i + k →
      arithmetic_point_condition X (k * (a + b + 1)) ((minpolyDiv (integral_parameter_space s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact arithmetic_point_zero X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem map_minpoly_div {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem trace_dual_basis_expansion_1 {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev exists_aeval_compatible_specialization (Θ : integral_coordinate_family_1 s) : integral_index_type s := (Θ : integral_index_type s)

theorem minpoly_div_coeff_specialize (Θ : integral_coordinate_family_1 s) (i : ℕ) :
    (((minpolyDiv (integral_parameter_space s) Θ).coeff i : integral_coordinate_family_1 s) : integral_index_type s) =
      (((minpolyDiv (extension_index_2 s) (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ))).coeff i : (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯) :
        integral_index_type s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (map_minpoly_div (integral_coordinate_family_1 s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (map_minpoly_div ((extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (integral_parameter_space s) (exists_aeval_compatible_specialization Θ) = minpolyDiv (extension_index_2 s) (exists_aeval_compatible_specialization Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := extension_index_2 s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem map_aeval_minpoly_derivative (Θ : integral_coordinate_family_1 s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (integral_parameter_space s) Θ)) : integral_coordinate_family_1 s) : integral_index_type s) =
      ((Polynomial.aeval (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ))
        (Polynomial.derivative (minpoly (extension_index_2 s) (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ)))) :
          (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯) : integral_index_type s) := by
  have e1 := Polynomial.aeval_algHom_apply (integral_coordinate_family_1 s).val Θ (Polynomial.derivative (minpoly (integral_parameter_space s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯).val (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ))
    (Polynomial.derivative (minpoly (extension_index_2 s) (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (integral_parameter_space s) Θ = minpoly (integral_parameter_space s) (exists_aeval_compatible_specialization Θ) :=
    (minpoly.algHom_eq (integral_coordinate_family_1 s).val Subtype.val_injective Θ).symm
  have dot_product_singleton_words : minpoly (extension_index_2 s) (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ)) = minpoly (extension_index_2 s) (exists_aeval_compatible_specialization Θ) :=
    (minpoly.algHom_eq ((extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, dot_product_singleton_words, minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem derivative_mul_eq_trace_sum {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (trace_dual_basis_expansion_1 pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem specialization_is_regular_real_function (Θ : integral_coordinate_family_1 s) : IsIntegral (extension_index_2 s) (exists_aeval_compatible_specialization Θ) :=
  (Θ.2 : IsIntegral (integral_parameter_space s) (exists_aeval_compatible_specialization Θ)).tower_top

theorem specialized_minpoly_nat_degree_eq (Θ : integral_coordinate_family_1 s) :
    (minpoly (extension_index_2 s) (exists_aeval_compatible_specialization Θ)).natDegree = (minpoly (integral_parameter_space s) Θ).natDegree := by
  have int : IsIntegral (integral_parameter_space s) (exists_aeval_compatible_specialization Θ) := Θ.2
  have m : minpoly (integral_parameter_space s) Θ = minpoly (integral_parameter_space s) (exists_aeval_compatible_specialization Θ) :=
    (minpoly.algHom_eq (integral_coordinate_family_1 s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) int, (minpoly.monic int).natDegree_map]

theorem mul_coeff_mem_weight_filtration {Θ x y : integral_coordinate_family_1 s} (hx : (x : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯)
    (hy : (y : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (integral_parameter_space s) Θ).coeff i * y : integral_coordinate_family_1 s) : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ := by
  have hb : (((minpolyDiv (integral_parameter_space s) Θ).coeff i : integral_coordinate_family_1 s) : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ := by
    rw [minpoly_div_coeff_specialize]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem integral_coordinate_trace_identity {Θ x y : integral_coordinate_family_1 s} (hx : (x : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯)
    (hy : (y : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯) {P : ℕ → integral_parameter_space s}
    (hP : ∀ i, algebraMap (integral_parameter_space s) (extension_index_2 s) (P i) =
      Algebra.trace (extension_index_2 s) (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ ⟨_, mul_coeff_mem_weight_filtration hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (integral_parameter_space s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (integral_parameter_space s) Θ).natDegree, restrict_derivation_to_int (P i) * Θ ^ i := by
  haveI : FiniteDimensional (extension_index_2 s) (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ := adjoin.finiteDimensional (specialization_is_regular_real_function Θ)
  have h := derivative_mul_eq_trace_sum (adjoin.powerBasis (specialization_is_regular_real_function Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (extension_index_2 s) (adjoin.powerBasis (specialization_is_regular_real_function Θ)).gen).coeff i * ⟨y, hy⟩ :
      (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯) = ⟨_, mul_coeff_mem_weight_filtration hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : integral_index_type s => (x : integral_index_type s) * t * y) (minpoly_div_coeff_specialize Θ i).symm)
  have dim : (adjoin.powerBasis (specialization_is_regular_real_function Θ)).dim = (minpoly (integral_parameter_space s) Θ).natDegree :=
    specialized_minpoly_nat_degree_eq Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : integral_index_type s => t * y * x) (map_aeval_minpoly_derivative Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (integral_coordinate_family_1 s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem projective_point_condition_mono_1 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : projective_point_field_condition X a P) (hab : a ≤ b) :
    projective_point_field_condition X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def adjoin_degree_bound (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def doubled_adjoin_degree_budget (b : ℕ) : ℕ := 2 * (b * (adjoin_degree_bound b + b * b + b) + b)

def matrix_norm_scale (b : ℕ) : ℕ := (b + 1) * (b + adjoin_degree_bound b + doubled_adjoin_degree_budget b + b)

theorem minpoly_bound_of_matrix_norm_bound (hH : arithmetic_point_stability) (hC : integral_extension_condition_8) (hM : integral_extension_condition_61) {G : ℕ → ℕ}
    (hG : ∀ b, matrix_norm_scale b ≤ G b) : integral_growth_condition G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (extension_index_2 s) (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ := adjoin.finiteDimensional (specialization_is_regular_real_function Θ)
  have rank : Module.finrank (extension_index_2 s) (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ ≤ b := by
    rw [adjoin.finrank (specialization_is_regular_real_function Θ), specialized_minpoly_nat_degree_eq]
    exact hn
  have mono : ∀ {a c : ℕ} {y : integral_coordinate_family_1 s}, arithmetic_point_condition X a y → a ≤ c → arithmetic_point_condition X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : integral_coordinate_family_1 s}, arithmetic_point_condition X a y → arithmetic_point_condition X c y' → arithmetic_point_condition X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, arithmetic_point_condition X (adjoin_degree_bound b) ((minpolyDiv (integral_parameter_space s) Θ).coeff i) := fun i => by
    refine mono (minpoly_div_coeff_size_bound hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (extension_index_2 s) (exists_aeval_compatible_specialization Θ)) hX rank hΘ).1.2 i) ?_
    rw [adjoin_degree_bound]
    gcongr
  have deriv : arithmetic_point_condition X (adjoin_degree_bound b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (integral_parameter_space s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact arithmetic_point_condition_sum_1 hH hX b _ fun i hi =>
      mul (quot i) (mono (arithmetic_point_pow hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (integral_parameter_space s) Θ)) : integral_coordinate_family_1 s) : integral_index_type s) ∈
      (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ := by
    rw [map_aeval_minpoly_derivative]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (integral_parameter_space s) Θ)) ≠ 0 := fun h0 => by
    have h := map_aeval_minpoly_derivative Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (extension_index_2 s) (AdjoinSimple.gen (extension_index_2 s) (exists_aeval_compatible_specialization Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, h_loc_5653, h_loc_9762, h_loc_2054⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : integral_coordinate_family_1 s) (h : ℕ), (x : integral_index_type s) ∈ (extension_index_2 s)⟮exists_aeval_compatible_specialization Θ⟯ → arithmetic_point_condition X h x →
      ∃ e : Polynomial (integral_parameter_space s), bounded_integral_polynomial X ((b + 1) * (h + adjoin_degree_bound b + doubled_adjoin_degree_budget b + b)) e ∧
        restrict_derivation_to_int ν * x = Polynomial.aeval Θ e := fun x h hx variable_degree_and_coeff_le => by
    choose P hP lower_block_projection_1 using fun i =>
      (hM X _ b s _ _ (mul_coeff_mem_weight_filtration hx hy' i) hX rank (mul (mul variable_degree_and_coeff_le (quot i)) h_loc_2054)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (integral_parameter_space s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (integral_parameter_space s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + adjoin_degree_bound b + doubled_adjoin_degree_budget b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (integral_parameter_space s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine projective_point_condition_mono_1 hX (hC X _ s (P k) hX (lower_block_projection_1 k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [coefficient_height]⟩
    · rw [hν, integral_coordinate_trace_identity hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, h_loc_5653 ne, projective_point_condition_mono_1 hX (hC X _ s ν hX h_loc_9762).2.2 (le_trans ?_ (hG b)), ?_, fun y hy auxiliary_polynomial_substitution_1 => ?_⟩
  · change doubled_adjoin_degree_budget b + s * doubled_adjoin_degree_budget b ≤ _
    rw [matrix_norm_scale, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' h_loc_2054
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-restrict_derivation_to_int ν) * hν
  · obtain ⟨e, matrix_transform_bound_mono_1, he⟩ := expand y b hy auxiliary_polynomial_substitution_1
    exact ⟨e, ⟨matrix_transform_bound_mono_1.1.trans (hG b), fun k => projective_point_condition_mono_1 hX (matrix_transform_bound_mono_1.2 k) (hG b)⟩, he⟩

end IntermediateFieldAdjunction

theorem adjoined_field_condition : field_extension_condition_18 := fun hH _ hC hM =>
  ⟨IntermediateFieldAdjunction.matrix_norm_scale, fun _ _ hG => IntermediateFieldAdjunction.minpoly_bound_of_matrix_norm_bound hH hC hM hG⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
