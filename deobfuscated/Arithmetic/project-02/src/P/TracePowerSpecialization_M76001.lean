import P.ResidueBasisLifts_M62569

noncomputable section
namespace w_arith.UniformTestBounds.ValuedExtension_2
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [Mie_100 K L] (h : UniformClosureHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem trace_power_specialization (hf : Transcendental K f) {y : L} {p : K[X]} (hp : polynomial_valuation_condition_at_pair f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem valuation_lt_one_on_cover (hf : Transcendental K f) : ∀ y ∈ preserves_product_and_polynomial_of_approx W.toSubring f, (∀ β ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∀ p n,
    polynomial_valuation_condition_at_pair f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_adjoin_transcendental hf
  have cl := h.closure K L W hW f hf
  refine valuation_lt_one_of_power_traces (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (algebra_map_mem_of_abs_le_one V _).2 (hW q)) (mem_cover_of_approximation h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ preserves_product_and_polynomial_of_approx W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, trace_power_specialization h hW hf hp]
  exact (valuation_eval_lt_one_iff h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem valuation_extension_estimate (hf : Transcendental K f) (Λ : ResidueBasisLifts W f) [Fintype (exists_bounded_irreducible_cover W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_adjoin_transcendental hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, h_le_170, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with h_arg_1444
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, h_arg_1444, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => h_le_170 (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have h_loc_7993 : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, vanish_of_mul_vec_eq_zero, hV0, h1⟩ := eval_weighted_homogeneous_scale h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, h_mem_2162⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with h_arg_9439
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, h_arg_9439]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have h_loc_3353 : vanish_of_mul_vec_eq_zero.V.valuation x' = 1 := by rw [h_arg_9439, Valuation.map_mul, hp1 vanish_of_mul_vec_eq_zero hV0, h1, one_mul]
  refine (valuation_lt_one_on_cover h hW hf x' h_mem_2162 ?_ vanish_of_mul_vec_eq_zero hV0).ne h_loc_3353
  intro β hβ q n hq
  have h_mem_2008 : ∀ V ∈ exists_bounded_irreducible_cover W f, β ∈ V.V := mem_cover_of_approximation h hW hf hβ
  have hμ : ∀ i : (Σ V : exists_bounded_irreducible_cover W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.dist_le_of_rare_residue_error β) i.2 : _) : i.1.1.extended_coordinate_values) ∈
      (ResidueField W)⟮i.1.1.dist_le_of_rare_residue_error f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.dist_le_of_rare_residue_error β) i.2).2
  choose r h_loc_11683 h_loc_11005 h_loc_5812 using fun i => exists_lift_in_simple_subfield h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with h_arg_1171
  have h_loc_23216 : ∀ i, ∀ V ∈ exists_bounded_irreducible_cover W f, r i ∈ V.V := fun i V hV => mem_cover_of_mem h hW hf (h_loc_11683 i) i.1.2 hV (h_loc_11005 i)
  have bV : ∀ i, ∀ V ∈ exists_bounded_irreducible_cover W f, Λ.b i ∈ V.V := fun i => mem_cover_of_approximation h hW hf (Λ.mem i)
  have hz : ∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (h_loc_23216 i V hV) (bV i V hV)
    refine (V.valuation_bound_of_cusp_coeffs (sub_mem (h_mem_2008 V hV) sV)).1 ?_
    rw [V.red_sub (h_mem_2008 V hV) sV, residue_sum_smul_2 _ _ _ fun i _ => V.V.mul_mem _ _ (h_loc_23216 i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : exists_bounded_irreducible_cover W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.dist_le_of_rare_residue_error β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.reduce_prime_pow_mul (h_loc_23216 _ V hV) (bV _ V hV), h_loc_5812 ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.reduce_prime_pow_mul (h_loc_23216 _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have h_mem_430 : ∀ V ∈ exists_bounded_irreducible_cover W f, x' ∈ V.V := fun V hV => by
    rw [h_arg_9439]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have eval2_smul_of_is_homogeneous := trace_valuation_lt_one h hW hf (x := x' * z) (fun V hV => valuation_mul_lt_one_of_mem_left V.V (h_mem_430 V hV) (hz V hV)) hV0
  have trace_bound_of_entry_bounds : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, h_loc_11683 i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [h_arg_1171, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', h_loc_7993, mul_zero, smul_zero]
  obtain ⟨q', hq', h_loc_2066⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_mem_2162 hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((trace_power_specialization h hW hf hq).symm.trans (trace_power_specialization h hW hf hq'))
  subst qq
  refine (valuation_eval_lt_one_iff h hW hf hV0 h_loc_2066).1 ?_ n
  rw [← trace_power_specialization h hW hf hq, trace_bound_of_entry_bounds]; exact eval2_smul_of_is_homogeneous

theorem card_coordinate_extension (hf : Transcendental K f) (Λ : ResidueBasisLifts W f) [Fintype (exists_bounded_irreducible_cover W f)] :
    Fintype.card (Σ V : exists_bounded_irreducible_cover W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_adjoin_transcendental hf
  exact (finrank_eq_card_basis (Basis.mk (alg_100 h hW hf Λ) (valuation_extension_estimate h hW hf Λ).ge)).symm

end w_arith.UniformTestBounds.ValuedExtension_2
