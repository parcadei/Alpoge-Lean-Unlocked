import P.EvalWeightedHomogeneousScale_M55301
import P.MonicSpecializationBound_M46559

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

def function_symmetry_subgroup {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S,
    (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by
      simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : period_coordinate_space (Fin g) → ℂ}

theorem Wei_100.eval_weighted_homogeneous_scale (h : Wei_100 N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    Wei_100 (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.integral_of_derivation_valuation_bounds
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a =>
    ?_⟩
  · simp only [f₂, period_map_real_smul, Prod.smul_fst, complexify_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [stable_of_integral_pairing, smul_add, real_pairing_smul_left_1, real_pairing_smul_right_2,
      smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem Wei_100.weighted_frame_translated_product (h : is_period_matrix Ω) (hF : Wei_100 N Ω q F)
    (hG : Wei_100 N Ω q G) (x : period_coordinate_space (Fin g)) :
    Wei_100 N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : period_transformation_law Ω q F) : Wei_100 0 Ω q F :=
    ⟨hF, fun l => funext fun a => by simp [stable_of_integral_pairing, real_pairing, complex_phase]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.integral_of_derivation_valuation_bounds.stable_of_integral_pairing h x)).mul (zero (hG.integral_of_derivation_valuation_bounds.stable_of_integral_pairing h (-x)))).integral_of_derivation_valuation_bounds
      using 2 with a
    simp only [Pi.mul_apply, stable_of_integral_pairing, add_comm a]
    rw [mul_mul_mul_comm, ← complex_phase_add, real_pairing_neg_left]
    simp [complex_phase_zero]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [stable_of_integral_pairing, add_assoc]
    rw [mul_mul_mul_comm, ← complex_phase_add, real_pairing_add_right_1, real_pairing_add_right_1,
      real_pairing_skew_2 _ (-x), real_pairing_neg_left, real_pairing_skew_2 x]
    push_cast
    congr 2
    ring

theorem Wei_100.exists_derivative_of_vanishing (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0)
    (hF : Wei_100 N Ω 1 F) (x y : period_coordinate_space (Fin g)) :
    ∃ u : period_coordinate_space (Fin g) → ℂ, u y ≠ 0 ∧ Wei_100 (2 * N) Ω 1 fun a =>
      F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (normalized_point_ne_zero h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => exi_109 N Ω (-x + (2 : ℝ)⁻¹ • a) b * exi_109 N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using Wei_100.eval_weighted_homogeneous_scale (r := 2)
    ((hF.weighted_frame_translated_product h (weighted_frame_generic_point h hN b) x).mul ((weighted_frame_generic_point h hN c).pow 2))
      two_ne_zero

def matrix_to_period : matrix_parameter_space (Fin g) →ₗ[ℚ] period_coordinate_space (Fin g) where
  toFun := geometric_differential
  map_add' a b := by ext <;> simp [geometric_differential]
  map_smul' t a := by ext <;> simp [geometric_differential, Rat.smul_def]

theorem exists_outside_lattice_span {e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} (h : ∀ l,
    admissible_period_coordinates (e (period_lattice_vector l))) :
    ∃ p : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g), ∀ a,
      geometric_differential (p a) = e (geometric_differential a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ matrix_to_period) a ∈ LinearMap.range matrix_to_period := by
    obtain ⟨m, m₀, hm⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨l, hl⟩ := mem_period_kernel_iff.1 hm
    obtain ⟨b, hb⟩ := exists_differential_of_admissible_periods (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul,
      Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective matrix_to_period geometric_differential_injective).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := matrix_to_period) (h := geometric_differential_injective) _⟩

variable {L : AddSubgroup (matrix_parameter_space (Fin g))}

theorem period_function_condition_1.period_function_neg (h : period_function_condition_1 Ω L q F) : period_function_condition_1 Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a =>
    ?_⟩
  · simp only [f₂, period_vector_neg, Prod.fst_neg, complexify_neg, neg_dotProduct, dotProduct_neg,
      neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _,
      show geometric_differential (-l) = -geometric_differential l from map_neg matrix_to_period l]
    simp only [stable_of_integral_pairing, neg_add, real_pairing_neg_left, real_pairing_skew_2 _ (-a),
      ← real_pairing_skew_2]

namespace ComplexTorusAction

variable {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ} {a a' : matrix_parameter_space (Fin g)}

theorem period_vanishing_iff_of_action (h' : period_function_condition_1 X.Ω X.lattice q F') (c : galois_period_compatibility σ.1
    (X.action σ) F F')
    (e : X.action σ a = a') : F' (geometric_differential a') = 0 ↔ F (geometric_differential a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.exists_finite_congruence_representatives_1 σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [TranslatedFrame, e, eq_comm] using TranslatedFrame.integral_condition_of_dvd n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (geometric_differential b),
    stable_of_integral_pairing, mul_eq_zero, or_iff_right (complex_phase_ne_zero _),
    ← show geometric_differential _ = geometric_differential _ + geometric_differential _ from map_add matrix_to_period _ _,
      add_neg_cancel_left]

variable (X) in
def polynomial_index_subgroup : AddSubgroup (matrix_parameter_space (Fin g)) where
  carrier := {a | (a : matrix_parameter_space (Fin g) ⧸ X.lattice) ∈ X.nor_100}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def index_lattice : AddSubgroup (matrix_parameter_space (Fin g)) :=
  function_symmetry_subgroup (S := (· ∘ geometric_differential) '' {F | period_function_condition_1 X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.period_function_neg, funext fun a => e ▸ congrArg F (map_neg matrix_to_period a).symm⟩)
      X.polynomial_index_subgroup

variable (X q) in
noncomputable def period_subgroup_2 : AddSubgroup (period_coordinate_space (Fin g)) :=
  function_symmetry_subgroup (S := {F | period_function_condition_1 X.Ω X.lattice q F}) (fun _ h => h.period_function_neg)
    ((X.index_lattice q).map matrix_to_period.toAddMonoidHom)

theorem reindex_mem_iff_mem_lattice : geometric_differential a ∈ X.period_subgroup_2 q ↔ a ∈ X.index_lattice q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add matrix_to_period x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add matrix_to_period x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem action_mem_index_lattice (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.index_lattice (r ^ 2))
    (e : X.action σ a = a') :
    a' ∈ X.index_lattice (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.exists_equivariant_period_action r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : matrix_parameter_space (Fin g)} (e : X.action σ⁻¹ b' = b) :=
    period_vanishing_iff_of_action (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' :=
      x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem weighted_frame_of_homogeneous_eval (h : period_function_condition_1 X.Ω X.lattice q F) : Wei_100 k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := exists_differential_of_admissible_periods (period_lattice_vector_condition l)
  have e := h.2 _ (X.exponent a (mem_period_kernel_iff.2 ⟨l, ha⟩))
  rwa [show geometric_differential (k • a) = k • geometric_differential a from map_nsmul matrix_to_period k a, ha,
    ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end ComplexTorusAction

theorem polynomial_elimination_of_matrix_cut (cut : integer_matrix_condition_5) : reduction_elimination_condition := by
  refine ⟨fun t => polynomial_level_bound t (2 * (t * t)) ^ 2, by unfold polynomial_level_bound; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.period_subgroup_2 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.period_subgroup_2 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.period_subgroup_2 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ :=
    cut g (2 * (r * k)) X.Ω H {G | Wei_100 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.exi_130
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.weighted_frame_of_homogeneous_eval hF).eval_weighted_homogeneous_scale r₀).exists_derivative_of_vanishing X.exi_130 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show polynomial_level_bound g (2 * (r * k)) ^ 2 ≤
      polynomial_level_bound t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold polynomial_level_bound
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (polynomial_level_bound t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (polynomial_level_bound t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.polynomial_index_subgroup) : a ∈ X.index_lattice (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.index_lattice (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.index_lattice (r ^ 2)) :
    ∃ l, (c : ℝ) • (geometric_differential a - e (geometric_differential a)) = (k : ℝ) • period_lattice_vector l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.reindex_mem_iff_mem_lattice.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, period_lattice_vector_zsmul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_outside_lattice_span (e := e) fun l => by
    obtain ⟨a, ha⟩ := exists_differential_of_admissible_periods (period_lattice_vector_condition l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (mem_period_kernel_iff.2 ⟨l, ha⟩)))
    rw [show geometric_differential (k • a) = k • geometric_differential a from map_nsmul matrix_to_period k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [period_lattice_vector_add, period_lattice_vector_zsmul, period_lattice_vector_zsmul,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.index_lattice (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := exists_differential_of_admissible_periods (period_lattice_vector_condition l)
    convert X.exponent b (mem_period_kernel_iff.2 ⟨l, hb⟩) using 1
    refine geometric_differential_injective ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrix_to_period c _).trans (((congrArg _ (map_sub matrix_to_period _ _)).trans hl).trans
      (map_nsmul matrix_to_period k b).symm)
  replace range (a) : p a ∈ X.index_lattice (r ^ 2) := by
    rw [← X.reindex_mem_iff_mem_lattice, ← mem, hp, ← map_smul]
    exact range _
  have sym_reindex_eq_substitution (a b : matrix_parameter_space (Fin g)) :
    real_pairing (geometric_differential a) (geometric_differential b) = matrix_parameter_pairing a b := by
      simp [real_pairing, matrix_parameter_pairing, geometric_differential, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => geometric_differential_injective ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_reindex_eq_substitution, ← sym_reindex_eq_substitution, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanishes_on_chain X.exi_130 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.action_mem_index_lattice r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end NumberFieldEmbeddings_1
