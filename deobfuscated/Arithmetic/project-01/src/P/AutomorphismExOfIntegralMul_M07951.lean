import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.ContinuousAutomorphismLift_M19314
import P.MemLatticeIffExistsEmbedding_M39338
import P.ScaledProductLe_M02375
import P.ExistsScalarReduction_M45036

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem ex_zpow_1 (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem automorphism_ex_of_integral_mul {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, ex_zpow_1] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem automorphism_ex_inv_nat (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, ex_zpow_1]
  congr 1
  push_cast
  ring

theorem congruent_one_of_exp_eq {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := exists_int_of_ex_two_mul_eq_one (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero (1 / n)) (by
    rw [← AdjointGeneratingTriple.determinant_product_equations_add, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem transformed_coordinate_identity (z : r ≠ 0) (s : Adj_101 Ω) (s' : Adj_101 Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : FiniteRelationWitnesses (Fin g) r, EvenAutomorphicFunctionConditions Ω' (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) = c' * σ (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))) / c))
    {a : auxiliary_index_type (Fin g)} (ha : r • a ∈ NondegenerateAdjointRepresentation _) : EvenAutomorphicFunctionConditions Ω' (chain_of_injective_reindexing a) = c' * σ (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k a)) / c) := by
  obtain ⟨b, hb⟩ := exists_quadratic_slice_representative z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = exists_coordinate_slice_degree_lt_three b + l := ⟨a - exists_coordinate_slice_degree_lt_three b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (automorphic_norm_of_orbit_approximation s one_ne_zero).eve_101 (scaled_product_le k (exists_coordinate_slice_degree_lt_three b)) _ (scaled_product_mem_adjoint k hb)
  have p' := (automorphic_norm_of_orbit_approximation s' one_ne_zero).eve_101 (exists_coordinate_slice_degree_lt_three b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := exists_integer_scaled_pairing (n := r) (smul_slice_mem_adjoint z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := IntegralPolynomials_4.adjoint_pairings_integral hb hb
  have := automorphism_ex_of_integral_mul (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, auxiliary_substitution_scale, show (scaled_product_le k l).1 ⬝ᵥ (scaled_product_le k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [scaled_product_le], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem exists_computable_projective_orbit_bound (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : FiniteRelationWitnesses (Fin g) r → ℂ, CoordinateComplexityBounds (y · ≠ 0) →
      BlockNormalFormConditions ζ (D (g + r)) ⊤ y → ProjectiveOrbitConditions e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), Adj_101 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : FiniteRelationWitnesses (Fin g) (R g), σ (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) / c) = EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, DualLieFrames.ContinuousAutomorphismLift (fun t : ℚ => ex t) (fun a => EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) / c) σ N U ∧
        ∀ l ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g), ∃ l' ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := TupleClosureAxioms.H.exists_scalar_reduction
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have local_pair_relation : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨local_pair_relation, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N is_compatible_lie_extension => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) local_pair_relation (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at local_pair_relation h₁ h₂ tor
  have tendsto_inv_pow_at_top_zero : R * N ≠ 0 := mul_ne_zero local_pair_relation is_compatible_lie_extension
  have up : ∀ {m n : ℕ} {a : auxiliary_index_type (Fin g)}, m ∣ n → m • a ∈ NondegenerateAdjointRepresentation _ → n • a ∈ NondegenerateAdjointRepresentation _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := automorphism_ex_inv_nat σ (pow_ne_zero 2 tendsto_inv_pow_at_top_zero)
  obtain ⟨k', hk'⟩ := automorphism_ex_inv_nat σ.symm (pow_ne_zero 2 tendsto_inv_pow_at_top_zero)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 local_pair_relation
  have bracket_quadratic_form_le : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension
  obtain ⟨t, ht⟩ := congruent_one_of_exp_eq (pow_ne_zero 2 local_pair_relation) (k := k) (by
    have := automorphism_ex_of_integral_mul (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := congruent_one_of_exp_eq (pow_ne_zero 2 local_pair_relation) (k := k') (by
    have := automorphism_ex_of_integral_mul (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := congruent_one_of_exp_eq (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) (k := k' * k) (by
    have := automorphism_ex_of_integral_mul (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', h_loc_2249, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ tendsto_inv_pow_at_top_zero _ (fun b => (scaled_coordinate_ne_zero ⟨16 * f * N, by rw [hR]; ring⟩ tendsto_inv_pow_at_top_zero s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (scaled_coordinate_quotient tendsto_inv_pow_at_top_zero s k' c _)
  replace e := fun a => transformed_coordinate_identity tendsto_inv_pow_at_top_zero s s' hk' e (a := a)
  have d1 : ∀ a : auxiliary_index_type (Fin g), scaled_product_le 1 a = a := fun a => by simp [scaled_product_le]
  have e₁ : ∀ a, R • a ∈ NondegenerateAdjointRepresentation _ → EvenAutomorphicFunctionConditions Ω' (chain_of_injective_reindexing a) = c' / c * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) := fun a ha => by
    have := transformed_coordinate_identity local_pair_relation s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), DualLieFrames.T.norm_identity_of_congruent_action s local_pair_relation (fun _ => scaled_product_sub_mem_adjoint ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, derivation_residue_set, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • field_range_le_of_ratios_generate b + field_range_le_of_ratios_generate b' = chain_of_injective_reindexing (2 • exists_coordinate_slice_degree_lt_three b + exists_coordinate_slice_degree_lt_three b') := by
      ext i <;> simp [chain_of_injective_reindexing, field_range_le_of_ratios_generate, exists_coordinate_slice_degree_lt_three]
    simp only [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (smul_slice_mem_adjoint local_pair_relation b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (smul_slice_mem_adjoint two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.sym_101 s T u derivation_residue_set.eve_101 derivation_residue_set.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, AdjointGeneratingTriple.period_pair_smul_1, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := DualLieFrames.T.exists_compatible_representation_maps (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := DualLieFrames.T.mem_lattice_iff_exists_embedding.1 hx
    exact DualLieFrames.T.mem_lattice_iff_exists_embedding.2 (by simpa using derivation_residue_set.int l)
  have v₃ : ∀ l ∈ NondegenerateAdjointRepresentation _, ∃ l' ∈ NondegenerateAdjointRepresentation _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := IntegralPolynomials_4.mem_adjoint_representation_iff.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, IntegralPolynomials_4.mem_lattice_iff_int_pair.2 ⟨(f : ℤ) • y, rfl⟩, IntegralPolynomials_4.chain_reindex_injective ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := exists_translate_nonzero_norm s 0
  rw [zero_add] at a₂
  have bounded_polynomial_projection : d * c' = c := by
    have := DualLieFrames.T.norm_identity_of_congruent_action s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have h_loc_2054 : ∀ a b : auxiliary_index_type (Fin g), sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) = (auxiliary_polynomial_substitution_1 a b : ℚ) := fun a b => by
    simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]
  refine ⟨U ∘ₗ scaled_product_le k, ⟨fun l hl => v₂ _ (scaled_product_mem_adjoint k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (scaled_product_le k a) (by rw [← map_nsmul]; exact scaled_product_mem_adjoint k ha')
    rw [show scaled_product_le k' (scaled_product_le k a) = scaled_product_le (k' * k) a by simp [scaled_product_le, smul_smul, mul_comm],
      DualLieFrames.T.norm_identity_of_congruent_action s tendsto_inv_pow_at_top_zero (fun _ => scaled_product_sub_mem_adjoint ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, bounded_polynomial_projection, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := exists_integer_scaled_pairing ha hb
    have := automorphism_ex_of_integral_mul (pow_ne_zero 2 tendsto_inv_pow_at_top_zero) hk (t := auxiliary_polynomial_substitution_1 a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← auxiliary_substitution_scale] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← h_loc_2054, ← h_loc_2054, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, derivation_residue_set.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (scaled_product_mem_adjoint k hl)
    have := scaled_product_sub_mem_adjoint (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end finite_place_sum.K.DifferentialGeneratingSystem

end
