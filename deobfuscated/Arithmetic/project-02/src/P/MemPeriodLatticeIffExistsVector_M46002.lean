import P.LocalHolomorphicRepresentatives_M26766
import P.ExistsChartForParameterFiber_M67869
import P.MemPrimeMatrixLatticeIff_M39482
import P.MatrixBoundOfSplitMap_M98138

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem projective_addition_of_even_theta_relations {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : matrix_parameter_space (Fin g) →
    k} (h : EvenMatrixThetaRelations r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : matrix_parameter_function_condition r θ) :
      ProjectiveAdditionLaw r (residue_matrix_weight (r ^ 2) e θ) := by
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 tendsto_inv_pow_at_top_zero
  have h_loc_13373 : ∀ a (b : paired_residue_indices (Fin g) (r ^ 2)), residue_matrix_weight (r ^ 2) e θ a b = matrix_parameter_pairing_1 e θ
    (r ^ 2 • a) (matrix_parameter_of_residues b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have exists_monic_division_degree_bound : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have polynomial_family_relation_of_det_bound : ∀ b : paired_residue_indices (Fin g) (r ^ 2),
    -matrix_parameter_of_residues (-b) - matrix_parameter_of_residues b ∈ prime_matrix_lattice (Fin g) := fun b => by
    choose f hf using exists_monic_division_degree_bound
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_matrix_lattice_iff_2.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => exists_lattice_change_factor h (polynomial_family_relation_of_det_bound b)
  have infinite_place_nat_cast_5 : ∀ a (b : paired_residue_indices (Fin g) (r ^ 2)),
    matrix_parameter_pairing_1 e θ (-(r ^ 2 • a)) (matrix_parameter_of_residues b) =
      u (-b) * residue_matrix_weight (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_loc_13373, ← hu, neg_neg, ← theta_translate_neg_neg h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have derivation_residue_set : ∀ B : matrix_parameter_space (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, evr_100, blm_100⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_matrix_lattice_iff_2.1 (sq_smul_mem_lattice evr_100)
    obtain ⟨i, h1, -⟩ := exists_lattice_residue_representative m0 hz
    obtain ⟨v, -, wed_100⟩ := exists_lattice_change_factor h h1
    have := wed_100 (r ^ 2 • a)
    rw [← h_loc_13373, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (rational_character_ne_zero h _) blm_100 this
  · obtain ⟨b, evr_100, blm_100⟩ :=
      hs (matrix_parameter_of_residues i - matrix_parameter_of_residues j + ∑ s, matrix_parameter_of_residues (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → matrix_parameter_space (Fin g) :=
      Function.update (fun _ => c) o (matrix_parameter_of_residues i - matrix_parameter_of_residues j + ∑ s,
      matrix_parameter_of_residues (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using blm_100
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := exists_paired_residue_coefficients h tendsto_inv_pow_at_top_zero h₀ cd
      (Sum.elim (fun _ => matrix_parameter_of_residues j) (Sum.elim (fun _ =>
        -matrix_parameter_of_residues i) (Sum.elim γ fun s => -matrix_parameter_of_residues (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact nsmul_residue_mem_lattice m0 j
        · exact smul_neg (r ^ 2) (matrix_parameter_of_residues i) ▸ neg_mem
            (nsmul_residue_mem_lattice m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (nsmul_residue_mem_lattice m0 i)
              (nsmul_residue_mem_lattice m0 j))
              (sum_mem fun s _ => nsmul_residue_mem_lattice m0 _))
                (sq_smul_mem_lattice evr_100)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact sq_smul_mem_lattice c1
        · exact smul_neg (r ^ 2) (matrix_parameter_of_residues (l s)) ▸ neg_mem
            (nsmul_residue_mem_lattice m0 _))
      (by
        convert add_mem evr_100 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (matrix_parameter_of_residues (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, derivation_residue_set]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        theta_translate_neg_neg h,
        Pi.zero_apply, theta_transform_zero h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, infinite_place_nat_cast_5, ← h_loc_13373] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem theta_period_geometric_differential (m : ℕ) (a : matrix_parameter_space (Fin g)) :
    residue_matrix_weight m (fun t => complex_phase t) (fun a =>
      theta_value_1 Ω (geometric_differential a)) a = theta_period_value m Ω (geometric_differential a) := by
  funext b
  simp only [residue_matrix_weight, theta_period_value, stable_of_integral_pairing]
  congr 2
  · simp [matrix_parameter_pairing, real_pairing, matrix_parameter_of_residues, residue_period_coordinates, geometric_differential,
      dotProduct]
  · ext <;> simp [geometric_differential, matrix_parameter_of_residues, residue_period_coordinates]

theorem mem_period_lattice_iff_exists_vector_2 {a : period_coordinate_space (Fin g)} :
    a ∈ period_lattice_1 g ↔ ∃ l, a = period_lattice_vector l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, period_lattice_vector_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (period_lattice_vector_add l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [period_lattice_vector]⟩

private theorem period_congruent_of_proportional_theta_values (h : is_period_matrix Ω)
    {a a' : period_coordinate_space (Fin g)} {c : ℂ} (k : theta_period_value 4 Ω a = c • theta_period_value 4 Ω a') :
    ∃ l, a = a' + period_lattice_vector l := by
  have k₁ : ∀ x, stable_of_integral_pairing 1 ((4 : ℝ)⁻¹ • period_lattice_vector x) (theta_value_1 Ω) ((4 : ℝ) • a) =
      c * stable_of_integral_pairing 1 ((4 : ℝ)⁻¹ • period_lattice_vector x) (theta_value_1 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := exists_laurent_congruence (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := phase_translate_comp 1 (residue_period_coordinates r) (period_lattice_vector l) (theta_value_1 Ω)
    rw [h.theta_parity_transformation, period_operator_smul,
      show residue_period_coordinates r + period_lattice_vector l = (4 : ℝ)⁻¹ • period_lattice_vector x by
      rw [hl, period_lattice_vector_add, period_lattice_vector_zsmul, smul_add, Int.cast_natCast,
        residue_vector_eq_inv_smul_period]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have spe_100 : stable_of_integral_pairing 1 (residue_period_coordinates r) (theta_value_1 Ω)
      ((4 : ℝ) • a) = c * stable_of_integral_pairing 1 (residue_period_coordinates r) (theta_value_1 Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (complex_phase_ne_zero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, spe_100, mul_left_comm]
  have k₂ : ∀ x a i, theta_period_value 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • period_lattice_vector x) i =
      complex_phase (real_pairing (residue_period_coordinates i) ((4 : ℝ)⁻¹ • period_lattice_vector x) : ℝ) * complex_phase
        (-real_pairing (period_lattice_vector x) a : ℝ) *
        stable_of_integral_pairing 1 ((4 : ℝ)⁻¹ • period_lattice_vector (x + (2 : ℤ) • integer_series_to_laurent i)) (theta_value_1 Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [theta_period_value, stable_of_integral_pairing, stable_of_integral_pairing, residue_vector_eq_inv_smul_period,
      period_lattice_vector_add, period_lattice_vector_zsmul, ← mul_assoc, ← complex_phase_add, ← complex_phase_add]
    congr 2
    · simp only [smul_add, smul_smul, real_pairing_add_left, real_pairing_add_right_1,
        real_pairing_smul_left_1, real_pairing_smul_right_2]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, complex_phase (real_pairing (period_lattice_vector x) a : ℝ) • theta_period_value 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • period_lattice_vector x) =
      (c * complex_phase (real_pairing (period_lattice_vector x) a' : ℝ)) • theta_period_value 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • period_lattice_vector x) := fun x => by
    have z : ∀ t : ℝ, complex_phase t * complex_phase (-t : ℝ) = 1 :=
      fun t => by rw [← complex_phase_add]; simp [complex_phase_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (complex_phase (real_pairing (residue_period_coordinates i)
      ((4 : ℝ)⁻¹ • period_lattice_vector x) : ℝ) * c *
      stable_of_integral_pairing 1 ((4 : ℝ)⁻¹ • period_lattice_vector (x + (2 : ℤ) • integer_series_to_laurent i)) (theta_value_1 Ω)
        ((4 : ℝ) • a')) *
        (z (real_pairing (period_lattice_vector x) a) - z (real_pairing (period_lattice_vector x) a'))
  obtain ⟨l, hl⟩ :=
    h.exists_period_of_theta_proportional ((eq_inv_smul_iff₀ (complex_phase_ne_zero _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [period_lattice_vector_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • period_lattice_vector l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, complex_phase (real_pairing (period_lattice_vector x) a' : ℝ) * complex_phase (8 * real_pairing a'
    (period_lattice_vector l) : ℝ) *
      complex_phase (real_pairing (period_lattice_vector x) (period_lattice_vector l) : ℝ) = c * complex_phase
        (real_pairing (period_lattice_vector x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.theta_period_value_translate even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.theta_period_value_ne_zero even_two two_ne_zero _) this)
    simp only [← complex_phase_add, real_pairing_add_left, real_pairing_add_right_1,
      real_pairing_smul_left_1, real_pairing_smul_right_2]
    congr 1
    push_cast
    ring
  have hle_110 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [period_lattice_vector_zero, show ∀ y : period_coordinate_space (Fin g), real_pairing 0 y = 0 by
      simp [real_pairing], Complex.ofReal_zero, complex_phase_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (complex_phase _),
      mul_eq_left₀ (mul_ne_zero (complex_phase_ne_zero _) (complex_phase_ne_zero _))] at e1
    obtain ⟨z, hz⟩ :=
      integer_of_phase_two_mul_eq_one (r := real_pairing (period_lattice_vector x)
      (period_lattice_vector l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [real_pairing_period_vectors, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => hle_110 (0, -Pi.single i 1)
  choose q hq using fun i => hle_110 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [period_lattice_vector, hp, hq]

end

theorem theta_projective_addition_law (h : is_period_matrix Ω) :
    ProjectiveAdditionLaw 2 (theta_period_value 4 Ω) := by
  refine ⟨h.theta_period_value_ne_zero (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (projective_addition_of_even_theta_relations (even_theta_relations h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.theta_period_value_ne_zero even_two two_ne_zero (geometric_differential ((2 : ℚ)⁻¹ • a)))
    rw [← theta_period_geometric_differential, residue_matrix_weight, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, nsmul_residue_mem_lattice two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => theta_period_value 4 Ω a b := fun b =>
    (h.period_matrix_level_one.stable_of_integral_pairing h _).continuous_of_power_perturbation_bound.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_admissible_period_coordinates.prod dense_admissible_period_coordinates).induction
    (P := fun x : period_coordinate_space _ × period_coordinate_space _ =>
    MvPolynomial.eval (Sum.elim (theta_period_value 4 Ω x.1) (theta_period_value 4 Ω x.2)) P =
      theta_period_value 4 Ω (x.1 + x.2) i * theta_period_value 4 Ω (x.1 - x.2) i' * ∏ t,
        theta_period_value 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := exists_differential_of_admissible_periods hx
    obtain ⟨y, rfl⟩ := exists_differential_of_admissible_periods hy
    have := p2 x y
    simp only [theta_period_geometric_differential] at this
    rwa [show geometric_differential (x + y) = geometric_differential x + geometric_differential y by ext <;> simp [geometric_differential],
      show geometric_differential (x - y) = geometric_differential x - geometric_differential y by
        ext <;> simp [geometric_differential]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem exists_theta_projective_lattice_embedding (h : is_period_matrix Ω) :
    ∃ Λ, (∀ a, period_vector Ω a ∈ Λ ↔ a ∈ period_lattice_1 g) ∧
    ProjectiveLatticeEmbedding_1 (RingHom.id ℂ) Λ (theta_term 4 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_compact_period_representatives_1 (n := Fin g)
  have transfer_definable_iff_from_distinguished_model : ∀ m, Differentiable ℂ (theta_term m Ω) := fun m => differentiableOn_univ.1
    (differentiable_on_theta_family (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (period_lattice_1 g).map (P : period_coordinate_space (Fin g) →+ Fin g → ℂ) ↔
    a ∈ period_lattice_1 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : period_coordinate_space (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, transfer_definable_iff_from_distinguished_model 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, shifted_commutator_sandwich_eq_zero.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, theta_period_transformation h]
    exact smul_ne_zero (inv_ne_zero (complex_phase_ne_zero _)) (h.theta_period_value_ne_zero (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, mem_period_lattice_iff_exists_vector_2, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := period_congruent_of_proportional_theta_values h (a := a) (a' := b) (by
        rw [h.theta_eq_phase_smul, k, theta_period_transformation h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, theta_period_transformation h,
        h.theta_period_value_translate   (by
          decide), h.theta_eq_phase_smul, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : paired_residue_indices (Fin g) 2 → paired_residue_indices (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, residue_period_coordinates (D b) = residue_period_coordinates b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, theta_term 2 Ω ((2 : ℂ) • z) = fun b =>
      theta_term 4 Ω z (D b) := fun z => funext fun b => by
      simp only [theta_term, e1, smul_smul]
      norm_num
    have d1 := ((transfer_definable_iff_from_distinguished_model 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (transfer_definable_iff_from_distinguished_model 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => theta_term 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_theta_derivative_proportional (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := mul_106 a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact mem_period_lattice_iff_exists_vector_2.2 ⟨l, rfl⟩⟩

end ExplicitBounds_1.SchemeDifferential_1

end

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}

theorem projective_addition_law_of_theta {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : matrix_parameter_space (Fin g) → k} (h : EvenMatrixThetaRelations r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : matrix_parameter_function_condition r θ) :
      ProjectiveAdditionLaw r (residue_matrix_weight (r ^ 2) E θ) := projective_addition_of_even_theta_relations h hr h₀ hs

end ExplicitBounds_1.SchemeDifferential_1

end
