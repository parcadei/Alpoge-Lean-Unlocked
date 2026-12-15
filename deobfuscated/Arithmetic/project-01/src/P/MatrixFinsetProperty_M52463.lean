import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.ExistsContinuousLinearReindexing_M59455

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix finite_place_sum finite_place_sum.ControlledFiberMap ComplexTorusAction

namespace exists_split_polarized_torus_embedding

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem rational_period_is_even {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem lattice_quotient_representatives {L : AddSubgroup (auxiliary_index_type (Fin g))} (u : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g), ∀ x, N • x ∈ NondegenerateAdjointRepresentation (Fin g) →
      ((y x : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : auxiliary_index_type (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : auxiliary_index_type (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ L))
  let y : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := IntegralPolynomials_4.mem_lattice_iff_int_pair.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (nsmul_inv_smul N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem smul_trace_dual_mem (X : ComplexTorusAction g k Γ) {x : auxiliary_index_type (Fin g)} (hx : IsTraceDualFrame X.lattice x) : k • x ∈ NondegenerateAdjointRepresentation (Fin g) :=
  mem_of_integral_substitutions fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [auxiliary_substitution_skew_1, auxiliary_substitution_nsmul_left, ← substitution_smul_right, hz]
    push_cast
    ring⟩

theorem trace_dual_frame_of_representatives (X : ComplexTorusAction g k Γ) (σ : Γ) {x x' : auxiliary_index_type (Fin g)} (hx : IsTraceDualFrame X.lattice x)
    (e : X.action σ (x : auxiliary_index_type (Fin g) ⧸ X.lattice) = x') : IsTraceDualFrame X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (smul_trace_dual_mem X hx)
  obtain ⟨b, hb, hb'⟩ := X.exists_translated_frame_preserving_torsion σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [nsmul_inv_smul n₀]; exact hc)
  have cancel (v : auxiliary_index_type (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact nsmul_inv_smul m₀ v
  have ha : TranslatedFrame (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [TranslatedFrame, cancel, cancel, e]
  have key := X.ex_auxiliary_substitution_congr n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : auxiliary_polynomial_substitution_1 ((2 * (k * k)) • x) b = 2 * z := by
    rw [auxiliary_substitution_nsmul_left, ← hz, substitution_smul_right]
    push_cast
    ring
  have h₃ : auxiliary_polynomial_substitution_1 ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * auxiliary_polynomial_substitution_1 x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [auxiliary_substitution_nsmul_left, auxiliary_substitution_smul_right]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact AnalyticDifferentials.quadratic_exp_invariant_int_shift z, map_one] at key
  obtain ⟨z', hz'⟩ := rational_period_is_even key.symm
  exact ⟨z', by linarith⟩

theorem exists_action_representative (X : ComplexTorusAction g k Γ) {T : auxiliary_index_type (algebraic_valuation_subring (Fin g)) ≃ₗ[ℚ] auxiliary_index_type (algebraic_valuation_subring (Fin g))} {l : ℕ}
    (z : IsSymplecticLatticeComparison X.lattice T l) (σ : Γ) {a : auxiliary_index_type (algebraic_valuation_subring (Fin g))} (ha : a ∈ NondegenerateAdjointRepresentation _) : ∃ a' ∈ NondegenerateAdjointRepresentation _, ∀ i,
      X.action σ (proj_comp_smul_add i (T a) : auxiliary_index_type (Fin g) ⧸ X.lattice) = (proj_comp_smul_add i (T a') : auxiliary_index_type (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := lattice_quotient_representatives (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ NondegenerateAdjointRepresentation _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine trace_dual_frame_of_representatives X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (smul_trace_dual_mem X hx) _
  · rw [T.apply_symm_apply, projection_sigma_linear_map]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end exists_split_polarized_torus_embedding

open exists_split_polarized_torus_embedding in
theorem matrix_finset_property : exists_split_polarized_torus_embedding := by
  intro g k Γ X
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := exists_normalized_linear_relation X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ algebraic_valuation_subring (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := adjoint_approximation_block_diagonal fun _ : Fin 8 => X.exi_130
  obtain ⟨W, w, lin⟩ : ∃ W, Adj_101 W ∧ period_matrix_compatibility W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := scale_estimate_transform block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (chain_of_injective_reindexing a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (exists_period_complex_structure w) (exists_period_complex_structure block)
  have back : period_matrix_compatibility _ W T.symm.toLinearMap := (s'.polynomial_expression_bound_map_of_monomials s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.polynomial_expression_bound_map_of_monomials s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (proj_comp_smul_add i ∘ₗ T.toLinearMap) ∘ₗ aeval_eq_zero_iff_of_prime_relation q.symm
  let ψ (i : Fin 8) := aeval_eq_zero_iff_of_prime_relation q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aeval_eq_zero_iff_of_prime_relation q (T.symm a)) = proj_comp_smul_add i a :=
    congrArg (proj_comp_smul_add i) ((congrArg T (index_equiv_apply_symm q.symm _)).trans (T.apply_symm_apply a))
  have slice_intersection_dimension_bound (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ NondegenerateAdjointRepresentation _ := by
    simpa only [index_equiv_apply_symm] using map_mem_integral_lattice q (z.low (aeval_eq_zero_iff_of_prime_relation q.symm a) o)
  have isometry (a b) : ∑ i, auxiliary_polynomial_substitution_1 (φ i a) (φ i b) = auxiliary_polynomial_substitution_1 a b :=
    ((pairing_eq_sum_projections _ _).symm.trans (z.sp _ _)).trans (auxiliary_substitution_eq q.symm a b)
  have reindex : period_matrix_compatibility (W.submatrix q q) W (aeval_eq_zero_iff_of_prime_relation q.symm) := by simpa using period_compatibility_reindex q.symm (W.submatrix q q)
  have down (i) : period_matrix_compatibility _ _ (φ i) := matrix_compatibility_comp reindex (matrix_compatibility_comp lin (block_diagonal_projection_compatible i))
  have up (i) : period_matrix_compatibility _ _ (ψ i) := matrix_compatibility_comp (matrix_compatibility_comp (block_diagonal_compatibility_1 (W := fun _ : Fin 8 => X.Ω) i) back) (period_compatibility_reindex q W)
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : auxiliary_index_type (Fin g) ⧸ X.lattice) = (φ i a' : auxiliary_index_type (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (flat_bound_of_surjective_tests x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_lift_preserving_subgroup X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (NondegenerateAdjointRepresentation _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := exists_action_representative X z σ (map_mem_integral_lattice q.symm o)
      refine ⟨aeval_eq_zero_iff_of_prime_relation q a', map_mem_integral_lattice q m, fun i => (h i).trans ?_⟩
      change _ = ((proj_comp_smul_add i (T (aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a'))) : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice)
      rw [show aeval_eq_zero_iff_of_prime_relation q.symm (aeval_eq_zero_iff_of_prime_relation q a') = a' from index_equiv_apply_symm q.symm a']
  have h_loc_23683 (σ) (a a' : auxiliary_index_type (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : auxiliary_index_type (Fin g)) = (l • φ i a' : auxiliary_index_type (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (map_mem_integral_lattice q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.torus_approximation_of_linear_maps (orbit_approximation_submatrix q w) down isometry z.ne (fun a o i => z.up _ (map_mem_integral_lattice q.symm o) i) σ
    (u := Φ σ) (h_loc_23683 σ)
  let Y : ComplexTorusAction (8 * g) 1 Γ := ⟨W.submatrix q q, NondegenerateAdjointRepresentation _, Φ, orbit_approximation_submatrix q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  obtain ⟨N, height_degree_bound_3, hN⟩ := exists_continuous_linear_reindexing X.exi_130 (orbit_approximation_submatrix q w) up (Pi.single i₀ 1)
  obtain ⟨Q, rho_sq_eq, hQ⟩ := exists_continuous_linear_reindexing (orbit_approximation_submatrix q w) X.exi_130 down d
  have hN' (a) : N (chain_of_injective_reindexing a) = chain_of_injective_reindexing (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (chain_of_injective_reindexing a) = chain_of_injective_reindexing ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', height_degree_bound_3.1, fun a o => low _ fun i => by
    rw [slice_intersection_dimension_bound]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : auxiliary_index_type (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : auxiliary_index_type (Fin g) ⧸ X.lattice)
      rw [slice_intersection_dimension_bound, slice_intersection_dimension_bound]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', rho_sq_eq.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (map_mem_integral_lattice q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (map_mem_integral_lattice q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : auxiliary_index_type (Fin (8 * g))) : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : auxiliary_index_type (Fin g)) : auxiliary_index_type (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : auxiliary_index_type (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine dense_range_reindexing.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', substitution_reindex, substitution_reindex, ← isometry]
    simp [slice_intersection_dimension_bound, apply_ite, ite_apply, auxiliary_substitution_eq_1]
  · have m := retract _ (map_mem_integral_lattice q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [slice_intersection_dimension_bound, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • proj_comp_smul_add j (T (aeval_eq_zero_iff_of_prime_relation q.symm (ψ i₀ a))) = a from e] at m
  · refine dense_range_reindexing.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, slice_intersection_dimension_bound, d₁, -zsmul_eq_mul]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
