import P.IntegralConditionOfDvd_M51775
import P.AdjointOrbitDenominatorBound_M88036

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (auxiliary_index_type (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ τ : Γ} {a a' t t' : auxiliary_index_type (Fin g)}

def subgroup_level_condition (L : AddSubgroup (auxiliary_index_type (Fin g))) (q : ℕ) (t : auxiliary_index_type (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * auxiliary_polynomial_substitution_1 t l = z

def theta_function_space (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (auxiliary_index_type (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | period_function_condition_1 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem period_function_condition_1.mul (h : period_function_condition_1 Ω L q F) (h' : period_function_condition_1 Ω L q' G) : period_function_condition_1 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, AdjointGeneratingTriple.determinant_product_equations_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [trdeg_of_independent_coordinate_polynomials, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, AdjointGeneratingTriple.determinant_product_equations_add]
    ring

theorem period_function_condition_1.base_estimate_of_norm_transform (h_mem_2487 : Adj_101 Ω) (h : period_function_condition_1 Ω L q F) (ht : subgroup_level_condition L q t) :
    period_function_condition_1 Ω L q (trdeg_of_independent_coordinate_polynomials q (chain_of_injective_reindexing t) F) := by
  refine ⟨h.1.trdeg_of_independent_coordinate_polynomials h_mem_2487 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [period_uniformization_comp, period_uniformization_comp, add_comm, sym_reindex_eq_substitution, sym_reindex_eq_substitution, auxiliary_substitution_skew_1 l]
  refine congrArg (· • _) (AdjointGeneratingTriple.ex_eq_of_sub_even z ?_)
  have : (q : ℂ) * (auxiliary_polynomial_substitution_1 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem eq_zero_of_vanishes_on_chain (h_mem_2487 : Adj_101 Ω) {c : ℝ} (h : DifferentiablePointGerm Ω c F) (z : ∀ a, F (chain_of_injective_reindexing a) = 0) : F = 0 := by
  exact h.continuous_of_power_perturbation_bound.ext_on dense_rat continuous_zero fun x hx => (exists_preimage_of_nsmul_kernel hx).elim fun a e => e ▸ z a

theorem torsion_translate_ne_zero (h_mem_2487 : Adj_101 Ω) (r₀ : r ≠ 0) (t : auxiliary_index_type (Fin g)) : exists_torsion_scalar_translate Ω r t ≠ 0 := by
  refine fun e => h_mem_2487.automorphic_norm_ne_zero (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - chain_of_injective_reindexing t))
  rw [exists_torsion_scalar_translate, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), trdeg_of_independent_coordinate_polynomials, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (ex_ne_zero_2 _)

theorem differentiable_germ_smul {c : ℝ} (h : DifferentiablePointGerm Ω c F) (s : ℝ) : DifferentiablePointGerm Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : complex_of_rooted_direction_system (s • v) = (s : ℂ) • complex_of_rooted_direction_system v := funext fun i => by simp [complex_of_rooted_direction_system]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : eve_101 Ω (s • x) = (s : ℂ) • eve_101 Ω x := by simp only [eve_101, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem scaling_identity (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (trdeg_of_independent_coordinate_polynomials (s ^ 2 * c) b fun x => F (s • x)) = fun x => trdeg_of_independent_coordinate_polynomials c (s • b) F (s • x) := by
  funext x
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, smul_add, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2]
  congr 2
  push_cast
  ring

theorem height_chain_smul (a : auxiliary_index_type (Fin g)) (G : V (Fin g) → ℂ) :
    (trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing a) fun x => G ((r : ℝ) • x)) = fun x => trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (r • a)) G ((r : ℝ) • x) := by
  rw [reindex_nsmul_1, ← scaling_identity, mul_one, Nat.cast_pow]

theorem exists_unit_scale_germ (r₀ : r ≠ 0) (h : DifferentiablePointGerm Ω (r ^ 2 : ℕ) F) : ∃ G, DifferentiablePointGerm Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using differentiable_germ_smul h (r : ℝ)⁻¹

theorem eq_of_precomp_smul_eq (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem torsion_translate_smul_1 (a t : auxiliary_index_type (Fin g)) : trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing a) (exists_torsion_scalar_translate Ω r t) =
    ex (auxiliary_polynomial_substitution_1 t (r • a) : ℚ) • exists_torsion_scalar_translate Ω r (r • a + t) := by
  refine (height_chain_smul a _).trans (funext fun x => ?_)
  simp [period_uniformization_comp, sym_reindex_eq_substitution, exists_torsion_scalar_translate, reindex_add]

theorem exists_scalar_multiple_of_translate (h_mem_2487 : Adj_101 Ω) (r₀ : r ≠ 0) (h : DifferentiablePointGerm Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ NondegenerateAdjointRepresentation _ →
    trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • exists_torsion_scalar_translate Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ r₀ h
  refine (h_mem_2487.plane_interpolation_bound hG fun l => eq_of_precomp_smul_eq r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, exists_torsion_scalar_translate, trdeg_of_independent_coordinate_polynomials, indexing_zero, sym, ex]
  have := e ((r : ℚ)⁻¹ • lattice_pair_index_1 l) ((nsmul_inv_smul r₀ _).symm ▸ lattice_pair_index_mem l)
  rw [height_chain_smul, nsmul_inv_smul r₀, reindex_lattice_embedding] at this
  rw [this, ← AdjointGeneratingTriple.quadratic_exp_invariant_int_shift]
  exact congrArg (ex · • _) (by simp [lattice_pair_index_1, dotProduct])

theorem torsion_translate_smul (h_mem_2487 : Adj_101 Ω) (ha : r • a ∈ NondegenerateAdjointRepresentation _) (t : auxiliary_index_type (Fin g)) : trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing a) (exists_torsion_scalar_translate Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * auxiliary_polynomial_substitution_1 t (r • a) : ℚ) • exists_torsion_scalar_translate Ω r t := by
  obtain ⟨l, hl⟩ := mem_lattice_range_iff.1 ha
  have := period_uniformization_comp 1 (chain_of_injective_reindexing t) (chain_of_injective_reindexing (lattice_pair_index_1 l)) (EvenAutomorphicFunctionConditions Ω)
  rw [reindex_lattice_embedding, h_mem_2487.lattice_action_eq_sign_smul, ← reindex_lattice_embedding, AdjointGeneratingTriple.valuation_polynomial_smul, ← AdjointGeneratingTriple.quadratic_exp_invariant_int_shift, add_comm, ← reindex_add, sym_reindex_eq_substitution, auxiliary_substitution_skew_1] at this
  rw [torsion_translate_smul_1, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, exists_torsion_scalar_translate] at e ⊢
  rw [Rat.cast_add, AdjointGeneratingTriple.determinant_product_equations_add, show (((lattice_pair_index_1 l).1 ⬝ᵥ (lattice_pair_index_1 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [lattice_pair_index_1, dotProduct], mul_right_comm, e, mul_right_comm, ← AdjointGeneratingTriple.determinant_product_equations_add]
  congr 2
  push_cast
  ring

theorem torsion_translate_period (h_mem_2487 : Adj_101 Ω) (hr : Even r) (ha : a ∈ NondegenerateAdjointRepresentation _) (t : auxiliary_index_type (Fin g)) :
    trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing a) (exists_torsion_scalar_translate Ω r t) = ex ((2 * (r * auxiliary_polynomial_substitution_1 t a : ℚ) : ℝ) : ℂ) • exists_torsion_scalar_translate Ω r t := by
  rw [torsion_translate_smul h_mem_2487 (nsmul_mem ha r), substitution_smul_right]
  obtain ⟨l, rfl⟩ := mem_lattice_range_iff.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (AdjointGeneratingTriple.ex_eq_of_sub_even (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((lattice_pair_index_1 l).1 ⬝ᵥ (lattice_pair_index_1 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [lattice_pair_index_1, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace ComplexTorusAction

theorem period_condition_torsion_translate (hr : Even r) (ht : subgroup_level_condition X.lattice r t) :
    period_function_condition_1 X.Ω X.lattice (r ^ 2) (exists_torsion_scalar_translate X.Ω r t) := by
  have := differentiable_germ_smul (X.exi_130.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials X.exi_130 (chain_of_injective_reindexing t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [torsion_translate_period X.exi_130 hr (X.le hl), hz, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) z (by simp)]
  simp [ex]

theorem scaled_lattice_action_eq_self (r₀ : r ≠ 0) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    trdeg_of_independent_coordinate_polynomials 1 (((r * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l) G = G := eq_of_precomp_smul_eq r₀ (by
  rw [← h.2 _ (X.exponent _ (lattice_pair_index_mem l)), height_chain_smul, smul_smul, reindex_nsmul_1, reindex_lattice_embedding])

theorem exists_even_period_witnesses (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : FiniteRelationWitnesses (Fin g) (r * k) → ℂ, (∀ b, ¬ subgroup_level_condition X.lattice r (exists_coordinate_slice_degree_lt_three b) → c b = 0) ∧
      F = ∑ b, c b • exists_torsion_scalar_translate X.Ω r (exists_coordinate_slice_degree_lt_three b) ∧ ∀ b, ∃ u : FiniteRelationWitnesses (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        exists_torsion_scalar_translate X.Ω r (exists_coordinate_slice_degree_lt_three b) = ∑ l, ex (u l) • trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing (k • exists_coordinate_slice_degree_lt_three l)) F := by
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using AdjointGeneratingTriple.exists_smul_translate_of_periodic X.exi_130 (hr.mul_right k) hG (scaled_lattice_action_eq_self r₀ h)
  have card : Fintype.card (FiniteRelationWitnesses (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : FiniteRelationWitnesses (Fin g) (r * k)) : r • k • exists_coordinate_slice_degree_lt_three l = lattice_pair_index_1 (AdjointGeneratingTriple.up l) := geometric_differential_injective_1 (by
    rw [smul_smul, reindex_nsmul_1, coordinate_slice_range_eq, AdjointGeneratingTriple.integral_generator_mod_prime, smul_inv_smul₀ (NeZero.ne _), reindex_lattice_embedding])
  have part (b) : ∃ u : FiniteRelationWitnesses (Fin g) (r * k) → ℚ, c b • exists_torsion_scalar_translate X.Ω r (exists_coordinate_slice_degree_lt_three b) =
      ∑ l, ex (u l) • trdeg_of_independent_coordinate_polynomials (r ^ 2 : ℕ) (chain_of_injective_reindexing (k • exists_coordinate_slice_degree_lt_three l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (lattice_pair_index_1 (AdjointGeneratingTriple.up l)) + ((AdjointGeneratingTriple.up l).1 ⬝ᵥ (AdjointGeneratingTriple.up l).2 : ℤ), funext fun x =>
      (coordinate_slice_range_eq b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [AdjointGeneratingTriple.P, AdjointGeneratingTriple.S, height_chain_smul, vector, ← reindex_lattice_embedding, ← coordinate_slice_range_eq, sym_reindex_eq_substitution, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, AdjointGeneratingTriple.determinant_product_equations_add, Rat.cast_intCast, AdjointGeneratingTriple.quadratic_exp_invariant_int_shift, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : exists_torsion_scalar_translate X.Ω r (exists_coordinate_slice_degree_lt_three b) ∈ theta_function_space X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.base_estimate_of_norm_transform X.exi_130 fun y hy => by
        obtain ⟨z, hz⟩ := NumberFieldEmbeddings_1.exists_integer_substitution (lattice_pair_index_mem (AdjointGeneratingTriple.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, auxiliary_substitution_nsmul_left r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := exists_int_of_ex_two_mul_eq_one (smul_left_injective ℂ (torsion_translate_ne_zero X.exi_130 r₀ (exists_coordinate_slice_degree_lt_three b))
      (((torsion_translate_period X.exi_130 hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (AdjointGeneratingTriple.sum_relation_operators (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, exists_torsion_scalar_translate, coordinate_slice_range_eq, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem eq_zero_of_lattice_vanishing_1 (r₀ : r ≠ 0) (hr : Even r) (h : period_function_condition_1 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (chain_of_injective_reindexing a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_unit_scale_germ r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := Wei_100.adjoint_orbit_denominator_bound (k := 1) ⟨by simpa using hG, by simpa using scaled_lattice_action_eq_self r₀ h⟩
      X.exi_130 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • lattice_pair_index_1 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, nsmul_inv_smul r₀, nsmul_inv_smul m₀]
      exact X.exponent _ (lattice_pair_index_mem l))
    beta_reduce at this
    rw [← reindex_nsmul_1, nsmul_inv_smul r₀, reindex_smul_1, reindex_lattice_embedding, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end ComplexTorusAction

end NumberFieldEmbeddings_1
