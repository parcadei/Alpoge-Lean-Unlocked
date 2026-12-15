import P.IntegralSymplecticAffineMap_M10557
import P.HasDerivAtAffineLine_M71594
import P.DistLeOfRareResidueError_M44587

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : IntegralSymplecticAffineMap ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem norm_ex_eq_one (t : ℝ) : ‖ex t‖ = 1 := by simp [norm_ex_2]

theorem IntegralSymplecticAffineMap.symplectic_period_relation.symplectic_transform_formula (h : T.symplectic_period_relation Ω W κ) (c a : V ν) : trdeg_of_independent_coordinate_polynomials 1 c (EvenAutomorphicFunctionConditions Ω) a =
    κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)) * trdeg_of_independent_coordinate_polynomials 1 (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (EvenAutomorphicFunctionConditions W) (T.map a) := by
  rw [trdeg_of_independent_coordinate_polynomials, h.2.2, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, map_add, add_assoc, ← T.sym_map, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_add_right_1]
  simp only [ofReal_one, one_mul, ofReal_add, AdjointGeneratingTriple.determinant_product_equations_add]
  ring

theorem det_option_block_eq_det (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem IntegralSymplecticAffineMap.symplectic_period_relation.symplectic_residue_transform (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      exists_glued_residue_data Ω c = (κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c))) • exists_glued_residue_data W (T.map c + torsion_card_le_degree_pow 2 T.mat_110) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_block_eq_det A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.symplectic_transform_formula c 0
    simp only [trdeg_of_independent_coordinate_polynomials, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, AdjointGeneratingTriple.ex_zero_2, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, glued_value_none h_mem_2487.1, glued_value_none hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := glued_residue_phase_identity h_mem_2487 c a
    have h2 := (glued_residue_phase_identity hW (T.map c + torsion_card_le_degree_pow 2 T.mat_110) (T.map a)).const_mul
      (κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c)))
    simp only [h.symplectic_transform_formula c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem IntegralSymplecticAffineMap.extend_algebraically_independent_coordinates (T : IntegralSymplecticAffineMap ν) :
    ∃ γ : PhasedCongruenceEquiv ν, ∀ Ω W κ, Adj_101 Ω → Adj_101 W → T.symplectic_period_relation Ω W κ → γ.PrescribedLocalFactors Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (torsion_card_le_degree_pow n l) = torsion_card_le_degree_pow n l' := fun n l =>
    (T.map_lattice l).imp fun l' e => by rw [torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (torsion_card_le_degree_pow 2 T.mat_110)),
    fun a => ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map a)), fun n a a' => ?_, ⟨T.mat_110, by simp⟩,
    fun a => norm_ex_eq_one _, fun M l _ => ?_⟩, fun Ω W κ h_mem_2487 hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [congruent_mod_valuation, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.symm_preserves_lattice l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, torsion_card_le_degree_pow, torsion_card_le_degree_pow, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_lattice_embedding, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1)]
    generalize T.mat_110.1 ⬝ᵥ l'.2 - T.mat_110.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, trdeg_of_independent_coordinate_polynomials, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.symplectic_residue_transform h_mem_2487 hW
    have e : (of fun i j => exists_glued_residue_data Ω (A i) j) = of (fun i j => (κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map (A i)))) *
        ((of fun i j => exists_glued_residue_data W (T.map (A i) + torsion_card_le_degree_pow 2 T.mat_110) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [period_matrix_factor, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, period_matrix_factor]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem IntegralSymplecticAffineMap.symplectic_period_relation.exists_projective_relation (h : T.symplectic_period_relation Ω W κ) (c : V ν) : ∃ a, ‖EvenAutomorphicFunctionConditions Ω a‖ = ‖κ‖ * ‖EvenAutomorphicFunctionConditions W c‖ := by
  refine ⟨T.map.symm (c - torsion_card_le_degree_pow 2 T.mat_110), ?_⟩
  rw [h.2.2, trdeg_of_independent_coordinate_polynomials, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    norm_ex_eq_one, one_mul]

end NumberFieldEmbeddings_1
