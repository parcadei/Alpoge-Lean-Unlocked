module
public import P.IntegralDifferentialBasis_M87205

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

theorem mem_iff_valuation_le_one {f : L} : f ∈ R.W ↔ R.induced_real_valuation f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem residue_factorization_eq_coordinate (f : L) (hf : f ∈ R.W) : R.exists_surjective_residue_map_1 f = R.prime_power_coordinate_hom ⟨f, hf⟩ := by
  simp [exists_surjective_residue_map_1, hf]

private theorem constant_map_of_mem_base (a : k) (ha : a ∈ R.base_valuation_subring) :
    R.constant_growth_data a = R.integer_to_subring ⟨a, ha⟩ := by
  simp [constant_growth_data, ha]

theorem residue_factorization_eq_coordinate_hom (f : R.W) : R.exists_surjective_residue_map_1 f = R.prime_power_coordinate_hom f :=
  residue_factorization_eq_coordinate _ f.2

theorem residue_eq_zero_of_not_mem {f : L} (hf : f ∉ R.W) : R.exists_surjective_residue_map_1 f = 0 := by
  simp [exists_surjective_residue_map_1, hf]

theorem constant_growth_eq_integer_map (a : R.base_valuation_subring) : R.constant_growth_data a = R.integer_to_subring a :=
  constant_map_of_mem_base _ a.2

@[simp] theorem residue_mul_eq_zero : R.exists_surjective_residue_map_1 0 = 0 := by
  rw [residue_factorization_eq_coordinate 0 (zero_mem _), ← map_zero R.prime_power_coordinate_hom]
  rfl

@[simp] theorem prime_local_projector_one : R.exists_surjective_residue_map_1 1 = 1 := by
  rw [residue_factorization_eq_coordinate 1 (one_mem _), ← map_one R.prime_power_coordinate_hom]
  rfl

theorem residue_factorization_add {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.exists_surjective_residue_map_1 (f + g) = R.exists_surjective_residue_map_1 f + R.exists_surjective_residue_map_1 g := by
  rw [residue_factorization_eq_coordinate _ (add_mem hf hg), residue_factorization_eq_coordinate _ hf, residue_factorization_eq_coordinate _ hg, ← map_add]
  rfl

theorem residue_factor_neg (f : L) : R.exists_surjective_residue_map_1 (-f) = -R.exists_surjective_residue_map_1 f := by
  by_cases hf : f ∈ R.W
  · rw [residue_factorization_eq_coordinate _ (neg_mem hf), residue_factorization_eq_coordinate _ hf, ← map_neg]
    rfl
  · rw [residue_eq_zero_of_not_mem hf, residue_eq_zero_of_not_mem (by rwa [neg_mem_iff]), neg_zero]

theorem residue_factorization_sub {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.exists_surjective_residue_map_1 (f - g) = R.exists_surjective_residue_map_1 f - R.exists_surjective_residue_map_1 g := by
  rw [sub_eq_add_neg, residue_factorization_add hf (neg_mem hg), residue_factor_neg, sub_eq_add_neg]

theorem reduction_mul_of_le_one {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.exists_surjective_residue_map_1 (f * g) = R.exists_surjective_residue_map_1 f * R.exists_surjective_residue_map_1 g := by
  rw [residue_factorization_eq_coordinate _ (mul_mem hf hg), residue_factorization_eq_coordinate _ hf, residue_factorization_eq_coordinate _ hg, ← map_mul]
  rfl

theorem residue_map_pow (f : L) (n : ℕ) : R.exists_surjective_residue_map_1 (f ^ n) = R.exists_surjective_residue_map_1 f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [residue_factorization_eq_coordinate _ (pow_mem hf n), residue_factorization_eq_coordinate _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have ten_101 : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n eq_zero_of_rat_mul_integral),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [residue_eq_zero_of_not_mem ten_101, residue_eq_zero_of_not_mem hf, zero_pow n.succ_ne_zero]

theorem residue_sum {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.exists_surjective_residue_map_1 (∑ i ∈ s, f i) = ∑ i ∈ s, R.exists_surjective_residue_map_1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_factorization_add (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem residue_factorization_prod {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.exists_surjective_residue_map_1 (∏ i ∈ s, f i) = ∏ i ∈ s, R.exists_surjective_residue_map_1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      reduction_mul_of_le_one (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem residue_eq_zero_iff_val_lt_one {f : L} (hf : f ∈ R.W) : R.exists_surjective_residue_map_1 f = 0 ↔ R.induced_real_valuation f < 1 := by
  rw [residue_factorization_eq_coordinate _ hf, R.valuation_compatibility_1]

theorem residue_ne_zero_iff_valuation_one {f : L} : R.exists_surjective_residue_map_1 f ≠ 0 ↔ R.induced_real_valuation f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, residue_eq_zero_iff_val_lt_one hf, not_lt]
    exact ⟨fun h => le_antisymm (mem_iff_valuation_le_one.1 hf) h, fun h => h.ge⟩
  · rw [residue_eq_zero_of_not_mem hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (mem_iff_valuation_le_one.2 h.le) hf⟩

private theorem residue_eq_zero_of_inv_not_mem {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.exists_surjective_residue_map_1 f = 0 := by
  by_contra h
  have h1 := residue_ne_zero_iff_valuation_one.1 h
  exact hinv (mem_iff_valuation_le_one.2 (by rw [map_inv₀, h1, inv_one]))

theorem residue_factorization_inv (f : L) : R.exists_surjective_residue_map_1 f⁻¹ = (R.exists_surjective_residue_map_1 f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← reduction_mul_of_le_one hf hinv, mul_inv_cancel₀ h0, prime_local_projector_one]
    · rw [residue_eq_zero_of_not_mem hinv, residue_eq_zero_of_inv_not_mem hinv, inv_zero]
  · rw [residue_eq_zero_of_not_mem hf, inv_zero,
      residue_eq_zero_of_inv_not_mem (f := f⁻¹) (by rwa [inv_inv])]

theorem residue_factorization_div {f g : L} (hf : f ∈ R.W) (hg : R.induced_real_valuation g = 1) :
    f / g ∈ R.W ∧ R.exists_surjective_residue_map_1 (f / g) = R.exists_surjective_residue_map_1 f / R.exists_surjective_residue_map_1 g := by
  have hinv : g⁻¹ ∈ R.W := mem_iff_valuation_le_one.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, reduction_mul_of_le_one hf hinv, residue_factorization_inv, div_eq_mul_inv]

theorem exists_residue_factorization_preimage (b : ArithmeticCompatibility) : ∃ f ∈ R.W, R.exists_surjective_residue_map_1 f = b := by
  obtain ⟨f, rfl⟩ := R.surjective_of_det_one b
  exact ⟨f, f.2, residue_factorization_eq_coordinate_hom f⟩

theorem exists_base_valuation_lift (b : analytic_growth_bound_of_local_estimates) : ∃ a ∈ R.base_valuation_subring, R.constant_growth_data a = b := by
  obtain ⟨a, rfl⟩ := R.intermediate_field_compatibility_2 b
  exact ⟨a, a.2, constant_growth_eq_integer_map a⟩

theorem constant_growth_compatible (a : k) :
    R.exists_surjective_residue_map_1 (algebraMap k L a) = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (R.constant_growth_data a) := by
  by_cases ha : a ∈ R.base_valuation_subring
  · rw [residue_factorization_eq_coordinate _ ha, constant_map_of_mem_base _ ha]
    exact R.valuation_compatibility_eq ⟨a, ha⟩
  · rw [residue_eq_zero_of_not_mem ha]
    simp [constant_growth_data, ha]

theorem constant_eq_zero_iff_valuation_lt_one {a : k} (ha : a ∈ R.base_valuation_subring) :
    R.constant_growth_data a = 0 ↔ R.induced_real_valuation (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility).injective, ← constant_growth_compatible,
    residue_eq_zero_iff_val_lt_one ha]

theorem residue_map_mul_constant {a : k} {f : L} (ha : a ∈ R.base_valuation_subring) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.exists_surjective_residue_map_1 (a • f) = R.constant_growth_data a • R.exists_surjective_residue_map_1 f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [reduction_mul_of_le_one ha hf, constant_growth_compatible]⟩

private def base_valuation_hom (R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility) : R.base_valuation_subring →+* R.W :=
  (algebraMap k L).restrict R.base_valuation_subring R.W fun _ ha => ha

private theorem coordinate_hom_comp_eq :
    R.prime_power_coordinate_hom.comp (base_valuation_hom R) = (algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility).comp R.integer_to_subring :=
  RingHom.ext fun a => R.valuation_compatibility_eq a

private theorem aeval_option_eq_eval_two {x : L} (hx : x ∈ R.W) (p : R.base_valuation_subring[X]) :
    aeval x p = ((p.eval₂ (base_valuation_hom R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem residue_aeval_4 {x : L} (hx : x ∈ R.W) (p : R.base_valuation_subring[X]) :
    R.prime_power_coordinate_hom (p.eval₂ (base_valuation_hom R) ⟨x, hx⟩) = aeval (R.exists_surjective_residue_map_1 x) (p.map R.integer_to_subring) := by
  rw [hom_eval₂, coordinate_hom_comp_eq, aeval_def, eval₂_map, residue_factorization_eq_coordinate _ hx]

theorem residue_comp_eq {x : L} (hx : x ∈ R.W) (p : R.base_valuation_subring[X]) :
    aeval x p ∈ R.W ∧ R.exists_surjective_residue_map_1 (aeval x p) = aeval (R.exists_surjective_residue_map_1 x) (p.map R.integer_to_subring) := by
  rw [aeval_option_eq_eval_two hx]
  exact ⟨Subtype.prop _, by rw [residue_factorization_eq_coordinate_hom, residue_aeval_4]⟩

theorem residue_bivariate_eval {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.base_valuation_subring[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.exists_surjective_residue_map_1 (aevalAeval x y p) =
      aevalAeval (R.exists_surjective_residue_map_1 x) (R.exists_surjective_residue_map_1 y) (p.map (mapRingHom R.integer_to_subring)) := by
  let E : R.base_valuation_subring[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (base_valuation_hom R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.base_valuation_subring[X][X] →ₐ[R.base_valuation_subring] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact aeval_option_eq_eval_two hx a
    · simp [E]
  have h2 : R.prime_power_coordinate_hom.comp E = ((aevalAeval (R.exists_surjective_residue_map_1 x) (R.exists_surjective_residue_map_1 y) :
      analytic_growth_bound_of_local_estimates[X][X] →ₐ[analytic_growth_bound_of_local_estimates] ArithmeticCompatibility) : _ →+* ArithmeticCompatibility).comp (mapRingHom (mapRingHom R.integer_to_subring)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact residue_aeval_4 hx a
    · simp [E, residue_factorization_eq_coordinate _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, residue_factorization_eq_coordinate_hom]
  exact congrArg (fun φ : _ →+* ArithmeticCompatibility => φ p) h2

theorem exists_algebraic_polynomial_lift {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.base_valuation_subring) :
    ∃ q : R.base_valuation_subring[X], q.map (algebraMap R.base_valuation_subring k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.base_valuation_subring k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem mem_specialized_subspace_iff {E : Submodule k L} {b : ArithmeticCompatibility} :
    b ∈ R.arithmetic_submodule E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.exists_surjective_residue_map_1 f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [residue_mul_eq_zero, residue_eq_zero_of_not_mem hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, residue_mul_eq_zero⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, h_mem_1994, rfl⟩ := hb
    obtain ⟨g, h_loc_2252, h_mem_530, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE h_loc_2252, add_mem h_mem_1994 h_mem_530, residue_factorization_add h_mem_1994 h_mem_530⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, h_mem_1994, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.exists_base_valuation_lift c
    exact ⟨a • f, E.smul_mem a hfE, (residue_map_mul_constant ha h_mem_1994).1, (residue_map_mul_constant ha h_mem_1994).2⟩

theorem reduction_le_iff {E : Submodule k L} {E' : Submodule analytic_growth_bound_of_local_estimates ArithmeticCompatibility} :
    R.arithmetic_submodule E ≤ E' ↔ ∀ f ∈ E, R.exists_surjective_residue_map_1 f ∈ E' := by
  rw [arithmetic_submodule, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem valuation_eq_one_of_residue {x : L} (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) :
    R.induced_real_valuation x = 1 :=
  residue_ne_zero_iff_valuation_one.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem adjoin_simple_inv {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem DegreePreservingParameter.exi_104 {x : L} (hx : R.DegreePreservingParameter x) : R.DegreePreservingParameter x⁻¹ := by
  have h1 := valuation_eq_one_of_residue hx.transcendental
  refine ⟨mem_iff_valuation_le_one.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [residue_factorization_inv]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [residue_factorization_inv, adjoin_simple_inv, adjoin_simple_inv]
    exact hx.finrank_eq

theorem ResidueFieldGeneration.point_transfer_of_ordered_family_iso {K : Type} [Field K] [Algebra K L] (h : R.ResidueFieldGeneration K) : R.PointTransferHypotheses := by
  obtain ⟨x, hx⟩ := h.exists_dedekind_data
  exact ⟨⟨_, hx⟩, h.integral_basis_comparison⟩

theorem PointTransferHypotheses.residue_generation_of_point_transfer (h : R.PointTransferHypotheses) : R.ResidueFieldGeneration L := by
  obtain ⟨x, hx⟩ := h.exists_dedekind_data
  refine ⟨⟨x, by simpa using hx⟩, h.integral_basis_comparison, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.exists_residue_factorization_preimage b
  exact subset_adjoin analytic_growth_bound_of_local_estimates _ ⟨f, by simpa using hf⟩

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
