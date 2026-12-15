import P.Value_M78820

noncomputable section

open DirectSum HomogeneousLocalization w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealSubspace

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)

lemma is_unit_value_of_powers {f : projective_image_space Y} (h0 : value_1 Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((value_1 Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def integer_matrix_to_field {f : projective_image_space Y} (h0 : value_1 Y f ≠ 0) : Away (exists_adjoint_grading Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (is_unit_value_of_powers Y h0)).comp (algebraMap (Away (exists_adjoint_grading Y) f) (Localization.Away f))

lemma map_away_mk {f : projective_image_space Y} {m : ℕ} (hf : f ∈ exists_adjoint_grading Y m) (h0 : value_1 Y f ≠ 0) (n : ℕ) (a : projective_image_space Y)
    (ha : a ∈ exists_adjoint_grading Y (n • m)) :
    integer_matrix_to_field Y h0 (Away.mk (exists_adjoint_grading Y) hf n a ha) = value_1 Y a / value_1 Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (exists_adjoint_grading Y) f) (Localization.Away f)) (Away.mk (exists_adjoint_grading Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (is_unit_value_of_powers Y h0) a
    (integer_matrix_to_field Y h0 (Away.mk (exists_adjoint_grading Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [integer_matrix_to_field, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma integer_matrix_map_injective_1 {f : projective_image_space Y} {m : ℕ} (hf : f ∈ exists_adjoint_grading Y m) (h0 : value_1 Y f ≠ 0) :
    Function.Injective (integer_matrix_to_field Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (exists_adjoint_grading Y) hf y
  rw [map_away_mk, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := eq_zero_of_graded_value_eq_zero Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma away_map_comp_to_field {f g x : projective_image_space Y} {m m' : ℕ} (hf : f ∈ exists_adjoint_grading Y m) (hg : g ∈ exists_adjoint_grading Y m')
    (hx : x = f * g) (h0 : value_1 Y f ≠ 0) (hx0 : value_1 Y x ≠ 0) :
    (integer_matrix_to_field Y hx0).comp (awayMap (exists_adjoint_grading Y) hg hx) = integer_matrix_to_field Y h0 := by
  have hg0 : value_1 Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (exists_adjoint_grading Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, map_away_mk, map_away_mk, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma div_coordinate_mem_chart_1 (b : Fin (Y.M + 1)) {v : K} (wed_100 : v ∈ projective_image_submodule Y) : v / Y.x b ∈ Y.exists_chart_for_parameter_fiber b := by
  induction wed_100 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma normalized_aeval_mem_chart_1 (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (wed_100 : v ∈ projective_image_submodule Y ^ n) :
    v / Y.x b ^ n ∈ Y.exists_chart_for_parameter_fiber b := by
  induction wed_100 using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (div_coordinate_mem_chart_1 Y b hw) h

lemma generator_value_ne_zero (b : Fin (Y.M + 1)) : value_1 Y (exists_geometric_bound_of_generators Y b) ≠ 0 := by
  rw [value_generator]
  exact Y.x_ne b

abbrev localization_to_function_field (b : Fin (Y.M + 1)) : Away (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b) →+* K :=
  integer_matrix_to_field Y (generator_value_ne_zero Y b)

lemma localization_map_mem_chart (b : Fin (Y.M + 1)) (y : Away (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b)) :
    localization_to_function_field Y b y ∈ Y.exists_chart_for_parameter_fiber b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (exists_adjoint_grading Y) (coeff_mem_of_mem_span Y b) y
  rw [map_away_mk, value_generator]
  obtain ⟨v, rfl⟩ := exists_direct_sum_of_mem_grading Y (show a ∈ exists_adjoint_grading Y n by simpa using ha)
  rw [value_direct_sum_of]
  exact normalized_aeval_mem_chart_1 Y b v.2

lemma localization_map_coordinate_eq_div (b i : Fin (Y.M + 1)) :
    localization_to_function_field Y b (Away.mk (exists_adjoint_grading Y) (coeff_mem_of_mem_span Y b) 1 (exists_geometric_bound_of_generators Y i) (by simpa using coeff_mem_of_mem_span Y i)) =
      Y.x i / Y.x b := by
  rw [map_away_mk, value_generator, value_generator, pow_one]

lemma exists_localization_preimage (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.exists_chart_for_parameter_fiber b) :
    ∃ y, localization_to_function_field Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, localization_map_coordinate_eq_div Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (projective_image_space Y) r ∈ exists_adjoint_grading Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact direct_sum_of_mem_grading Y 0 _
    refine ⟨Away.mk (exists_adjoint_grading Y) (coeff_mem_of_mem_span Y b) 0 _ hr, ?_⟩
    rw [map_away_mk, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨mixed_anticommutator_eq_scaled_delta, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨mixed_anticommutator_eq_scaled_delta + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨mixed_anticommutator_eq_scaled_delta, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨mixed_anticommutator_eq_scaled_delta * y2, map_mul _ _ _⟩

def homogeneous_chart_equiv_mv_polynomial (b : Fin (Y.M + 1)) : Away (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b) ≃+* Y.exists_chart_for_parameter_fiber b :=
  RingEquiv.ofBijective ((localization_to_function_field Y b).codRestrict (Y.exists_chart_for_parameter_fiber b) (localization_map_mem_chart Y b))
    ⟨fun _ _ h => integer_matrix_map_injective_1 Y (coeff_mem_of_mem_span Y b) _ (congrArg Subtype.val h),
      fun z => (exists_localization_preimage Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma chart_equiv_coe_eq_localization (b : Fin (Y.M + 1)) (y : Away (exists_adjoint_grading Y) (exists_geometric_bound_of_generators Y b)) :
    (homogeneous_chart_equiv_mv_polynomial Y b y : K) = localization_to_function_field Y b y := rfl

end w_arith.Hyperbolic_1.IdealSubspace
