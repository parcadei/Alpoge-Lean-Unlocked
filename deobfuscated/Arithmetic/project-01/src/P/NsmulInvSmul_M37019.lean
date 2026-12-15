import P.ExistsSubstHomPreservingConstant_M26175
import P.ExistsHermitianQuadraticPotential_M79824
import P.AlgebraicIndependentOfAdjoinEqTop_M06556
import P.PeriodCorrespondenceOfLatticeMembershi_M41707

namespace PlaneCurveParametrizationData.J

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K Filter Topology AdjointGeneratingTriple
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → FiniteRelationWitnesses (Fin g) 4 → ℂ}

noncomputable def complex_matrix_real_bilinear_form (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (weighted_product_bound H a b).im) (fun _ _ _ => by simp [weighted_product_bound, mulVec_add])
    (fun _ _ _ => by simp [weighted_product_bound, mulVec_smul]) (fun _ _ _ => by simp [weighted_product_bound]) fun _ _ _ => by simp [weighted_product_bound]

theorem pos_def_and_integral_of_theta (h : ConjugatePeriodLattice Ω σ Λ (BranchedFiberData g) G) (t : ThetaTransformationLaw Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, complex_matrix_real_bilinear_form H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (bihomogeneous_addition_of_orbit_approximation h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.localized_indicator_weight_sub_eq h.exists_kernel_vector_or_bounded_multiplier fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v wed_100 => ?_)), a2⟩
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := projective_lattice_embedding_weierstrass h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from wed_100, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : exi_110 4 Ω a = σ.symm (c * c₀⁻¹) • exi_110 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.four_tuple_congr, h.sg.four_tuple_congr, smul_smul, ← eq_inv_smul_iff₀ (ex_pow_succ_ne_zero _), smul_smul] at e
    have := (exists_square_decomposition_of_quartic.inj _ _).1 ⟨_, e⟩
    rw [show eve_101 Ω 0 = 0 by ext; simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.exists_kernel_vector_or_bounded_multiplier.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nsmul_inv_smul_1 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem exists_lattice_residue_representatives (h : ConjugatePeriodLattice Ω σ Λ (BranchedFiberData g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ BranchedFiberData g → (U a, a) ∈ G) : (∀ l ∈ BranchedFiberData g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ BranchedFiberData g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ BranchedFiberData g := by
    simpa [nsmul_inv_smul_1 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nsmul_inv_smul_1 hn, map_nsmul, add_sub_cancel]

theorem symplectic_pairing_integral {l l' : V (Fin g)} (h : l ∈ BranchedFiberData g) (h' : l' ∈ BranchedFiberData g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := GeometricMatrix.exists_lattice_repr_of_mem.1 h
  obtain ⟨l', rfl⟩ := GeometricMatrix.exists_lattice_repr_of_mem.1 h'
  exact ⟨_, sym_lattice_embedding _ _⟩

theorem ex_two_mul_eq_one_iff {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem branched_fiber_pairing_identity {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ BranchedFiberData g → ∀ b, (16 * p) • b ∈ BranchedFiberData g →
      σ (ex (16 * sym a b)) = ex (complex_matrix_real_bilinear_form H (U a) (U b))) {l l'} (h : l ∈ BranchedFiberData g) (h' : l' ∈ BranchedFiberData g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, complex_matrix_real_bilinear_form H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nsmul_inv_smul_1 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nsmul_inv_smul_1 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, sym_smul_left, sym_smul_right_2, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (complex_matrix_real_bilinear_form H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := ex_two_mul_eq_one_iff.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans ex_two_mul_eq_one_iff)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem exists_smul_of_pairing_dvd {p : ℕ} {l : V (Fin g)} (h : l ∈ BranchedFiberData g)
    (k : ∀ l' ∈ BranchedFiberData g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ BranchedFiberData g, l = p • l' := by
  obtain ⟨x, rfl⟩ := GeometricMatrix.exists_lattice_repr_of_mem.1 h
  choose a ha using fun i => k _ (GeometricMatrix.exists_lattice_repr_of_mem.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (GeometricMatrix.exists_lattice_repr_of_mem.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [sym_lattice_embedding] at ha hb
  refine ⟨_, GeometricMatrix.exists_lattice_repr_of_mem.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [exists_kernel_vector_or_bounded_multiplier] using ha i
  · simpa [exists_kernel_vector_or_bounded_multiplier] using hb i

theorem gaussian_twist_differentiable_germ (s : Adj_101 Ω) (h : H.IsHermitian)
    (k : ∀ a b, complex_matrix_real_bilinear_form H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : DifferentiablePointGerm Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      weighted_product_bound H (N *ᵥ eve_101 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ eve_101 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ eve_101 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, weighted_product_bound (Nᴴ * H * N) z y = weighted_product_bound H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [weighted_product_bound, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := SmoothMorphisms.integral_of_derivation_valuation_bounds s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : eve_101 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • eve_101 Ω a := hP ▸ map_smul P _ _
  have e2 : complex_of_rooted_direction_system ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • complex_of_rooted_direction_system a.1 := by ext; simp [complex_of_rooted_direction_system]
  simp only [← e1, definable_formula_exists_arrays, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem gaussian_translation_identity_1 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * weighted_product_bound H (z + l) (z + l)) *
      Complex.exp (Real.pi * (weighted_product_bound H z l + weighted_product_bound H l l / 2)) =
    ex (complex_matrix_real_bilinear_form H z l) * Complex.exp (-(Real.pi / 2) * weighted_product_bound H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, SmoothMorphisms.real_weighted_product_add, SmoothMorphisms.hermitian_pairing_swap_2 h z l]
  congr 1
  have := Complex.sub_conj (weighted_product_bound H z l)
  push_cast at this
  change _ = _ * ((weighted_product_bound H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def semilinear_period_condition (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ BranchedFiberData g, U l ∈ BranchedFiberData g) ∧ (∀ x ∈ BranchedFiberData g, ∃ l ∈ BranchedFiberData g, ∃ y ∈ BranchedFiberData g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ BranchedFiberData g → σ (EvenAutomorphicFunctionConditions Ω a) = F (U a) ∧
      ∀ b, n • b ∈ BranchedFiberData g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem theta_quasiperiodicity_and_graph (s : Adj_101 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), Adj_101 Ω' ∧ DifferentiablePointGerm Ω' 1 F ∧
    (∀ l ∈ BranchedFiberData g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ BranchedFiberData g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), semilinear_period_condition Ω σ (d • F) n U ∧ ∀ a, n • a ∈ BranchedFiberData g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_conjugate_period_lattice_3 s σ
  obtain ⟨H, ϑ, t, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h.exists_hermitian_quadratic_potential
  obtain ⟨pd, it⟩ := pos_def_and_integral_of_theta h t definable_formula_exists_arrays
  have sc : ∀ z y, (weighted_product_bound ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * complex_matrix_real_bilinear_form H z y := fun z y => by
    simp [weighted_product_bound, complex_matrix_real_bilinear_form, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, evr_100, blm_100, def_100, par_102⟩ := exists_lattice_period_matrix h.exists_kernel_vector_or_bounded_multiplier
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := eva_104 (16 * 1) (by omega)
      obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := exists_lattice_residue_representatives h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := mem_subfield_of_algebraic_sequence l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', le_one_sub_inv_mul, e⟩ := mem_subfield_of_algebraic_sequence l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' le_one_sub_inv_mul
      obtain ⟨k, hk⟩ := (branched_fiber_pairing_identity one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using symplectic_pairing_integral a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := par_102 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := eva_104 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := exists_lattice_residue_representatives h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := mem_subfield_of_algebraic_sequence l hl
    obtain ⟨a', a3, rfl⟩ := exists_smul_of_pairing_dvd (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (branched_fiber_pairing_identity hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.exists_continuous_linear_equiv_uniformization
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ eve_101 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, complex_matrix_real_bilinear_form H (N *ᵥ eve_101 Ω' a) (N *ᵥ eve_101 Ω' b) = 16 * sym a b := fun a b => by
    rw [def_100, sc]
    ring
  have ho := gaussian_twist_differentiable_germ s' t.norm_pairing_le_of_orthogonal c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 evr_100 blm_100
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nsmul_inv_smul_1 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => evr_100 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, bracket_quadratic_form_le _ (blm_100 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      gaussian_translation_identity_1 t.norm_pairing_le_of_orthogonal, c1, sym_smul_left, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := eva_104 (4 * n) (by omega)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := exists_lattice_residue_representatives h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ BranchedFiberData g → (4 * n) • (4⁻¹ : ℝ) • a ∈ BranchedFiberData g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => evr_100 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, mixed_anticommutator_eq_scaled_delta, e⟩ := mem_subfield_of_algebraic_sequence _ (blm_100 x hx)
    exact ⟨l, l1, Ψ.symm y, evr_100 _ (by simpa using mixed_anticommutator_eq_scaled_delta), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, show field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) 4) = 0 by ext <;> simp [field_range_le_of_ratios_generate], smul_smul] at this
    simpa [sym, ex_zero_2, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (complex_matrix_real_bilinear_form H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, sym_smul_left, sym_smul_right_2] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end PlaneCurveParametrizationData.J
