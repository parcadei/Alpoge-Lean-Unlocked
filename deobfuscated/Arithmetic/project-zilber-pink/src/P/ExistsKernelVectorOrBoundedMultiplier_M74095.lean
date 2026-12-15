import P.ExistsIntegralCommutatorExpansion_M20025
import P.ExistsFactorialUnitThresholdOfStd_M38972
import P.EvalTwoRelationOfAlgebraicCoefficients_M77925
import P.ExistsAdjoinCoeffsOfValuationCover_M40905

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4.X
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.Int_101
open Z.Ari_100 (matrix_degree_condition_1 finite_type_countable_fibre_relations smul_mem_of_den_dvd exists_witness_of_equiv_pullbacks congruence_subgroup_decomposition exists_entry_sub_one_eq_mul congruent_one_of_intertwining eq_of_nsmul_eq_of_pos)
open W (bounded_presentation_embedding valuative_differential_condition matrix_sequence_congruence aeval_eq_zero_iff_of_prime_relation)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends mul_comm_of_special_dimension det_eq_schur_complement_of_one)

theorem exists_intertwining_endomorphism {W : Type} [AddCommGroup W] [Module ℚ W] (Λ : AddSubgroup W) (den : ∀ u, ∃ d : ℚ, d ≠ 0 ∧ d • u ∈ Λ)
    (sep : ∀ u, (∀ k : ℕ, (3 : ℚ)⁻¹ ^ k • u ∈ Λ) → u = 0) (ω : W) (c : Module.End ℚ W) (h : ∀ a ∈ Λ, ∃ b ∈ Λ, c a = a + 9 • b)
    (m : ℕ) (m0 : 0 < m) (e : (c ^ m) ω = ω) : c ω = ω := by
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i, ∀ a ∈ Λ, ∃ b ∈ Λ, (c ^ i) a = a + 9 • b := fun i a ha => by
    induction i with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ i ih =>
      obtain ⟨b, evr_100, blm_100⟩ := ih
      obtain ⟨b', def_100, par_102⟩ := h _ (add_mem ha (nsmul_mem evr_100 9))
      exact ⟨b + b', add_mem evr_100 def_100, by rw [pow_succ', Module.End.mul_apply, blm_100, par_102, smul_add, add_assoc]⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain rfl | m1 := eq_or_ne m 1
  · simpa using e
  obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd m1
  have m0' := Nat.pos_of_mul_pos_left m0
  refine ih m (lt_mul_of_one_lt_left m0' hq.one_lt) m0' (sub_eq_zero.1 ?_)
  have s : ∑ i ∈ Finset.range q, (c ^ (m * i)) ((c ^ m) ω - ω) = 0 := by
    have := congrArg (· ω) (geom_sum_mul (c ^ m) q)
    simpa [← pow_mul, mul_comm m q, e, LinearMap.sum_apply, -map_sub] using this
  generalize (c ^ m) ω - ω = u at s
  obtain ⟨d, d0, d1⟩ := den u
  refine (smul_eq_zero_iff_right d0).1 (sep _ fun k => ?_)
  induction k with
  | zero => simpa using d1
  | succ k integrable_fderiv_smul =>
    rw [pow_succ', mul_smul]
    replace s := congrArg ((3 : ℚ)⁻¹ ^ k • d • ·) s
    simp only [Finset.smul_sum, ← map_smul, smul_zero] at s
    generalize (3 : ℚ)⁻¹ ^ k • d • u = v at s integrable_fderiv_smul
    choose b evr_100 blm_100 using fun i => exists_uniform_valuation_bound_of_is_algebraic (m * i) v integrable_fderiv_smul
    simp only [blm_100, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.smul_sum] at s
    have B := sum_mem fun i (_ : i ∈ Finset.range q) => evr_100 i
    generalize ∑ i ∈ Finset.range q, b i = B' at s B
    obtain rfl | n := eq_or_ne q 3
    · convert neg_mem B using 1
      linear_combination (norm := module) (9 : ℚ)⁻¹ • s
    obtain ⟨x, y, z⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq Nat.prime_three).2 n)
    have : (3 : ℚ) • (y • v - (3 * x) • B') = (x * q + y * (3 : ℕ)) • v := by linear_combination (norm := module) (-x) • s
    rw [z, one_smul] at this
    rw [← this, inv_smul_smul₀ three_ne_zero]
    exact sub_mem (zsmul_mem integrable_fderiv_smul y) (zsmul_mem B _)
variable {D₀ D : IsHypersurfacePresentation} {α : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p i j M Y : ℕ} {g₀ g₁ S : transform_compatible D₀.n ℚ} {g g' : transform_compatible D.n ℚ}
theorem idempotent_fixed_of_congruence (s : valuative_differential_condition D₀) (a : SurjectiveParabolicLieEndomorphism D₀.L g₀) (e : g₀ * g₁ = 1) (c : p.Coprime 3) (h1 : p ^ j • g₁ ∈ matrix_degree_condition_1 _) (hS : S ∈ matrix_degree_condition_1 _)
    (h : p ^ i • (g₀ - 1) = 9 • S) : ∀ ω ∈ matrix_sequence_congruence D₀, ω * g₀ = g₀ * ω := fun ω w => by
  have e' := mul_eq_one_comm.1 e
  have p0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at c)
  let u : (transform_compatible D₀.n ℚ)ˣ := ⟨g₀, g₁, e, e'⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : transform_compatible D₀.n ℚ ≃ₐ[ℚ] transform_compatible D₀.n ℚ, ∀ A, τ A = g₀ * A * g₁ :=
    ⟨MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct u), fun _ => rfl⟩
  have mem : ∀ k, τ^[k] ω ∈ eval_two_relation_of_algebraic_coefficients D₀.L ℚ ∧ Polynomial.aeval (τ^[k] ω) ω.charpoly = 0 := fun k => by
    induction k with
    | zero => exact ⟨chain_matrix_conditions_iff_descends.2 w, aeval_self_charpoly ω⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.aeval_algHom_apply τ, ih.2, map_zero, hτ]
      refine ⟨chain_matrix_conditions_iff_descends.2 fun x => ?_, rfl⟩
      rw [mul_assoc, a.exi_104 e, ← mul_assoc, mul_assoc g₀, chain_matrix_conditions_iff_descends.1 ih.1, ← mul_assoc, a, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
  letI : CommRing (eval_two_relation_of_algebraic_coefficients D₀.L ℚ) := { (inferInstance : Ring (eval_two_relation_of_algebraic_coefficients D₀.L ℚ)) with mul_comm a b := Subtype.ext (mul_comm_of_special_dimension D₀.mem a.2 b.2) }
  nontriviality (transform_compatible D₀.n ℚ)
  haveI : NoZeroDivisors (eval_two_relation_of_algebraic_coefficients D₀.L ℚ) := ⟨fun {x y} z => or_iff_not_imp_right.2 fun n => by
    obtain ⟨b, -, hb⟩ := det_eq_schur_complement_of_one s y.2 fun o => n (Subtype.ext o)
    exact Subtype.ext ((mul_one _).symm.trans (by rw [← hb, ← mul_assoc, show x.1 * y.1 = 0 from congrArg Subtype.val z, zero_mul]; rfl))⟩
  haveI := NoZeroDivisors.to_isDomain (eval_two_relation_of_algebraic_coefficients D₀.L ℚ)
  obtain ⟨k, l, lt, z⟩ := (ω.charpoly.rootSet_finite (eval_two_relation_of_algebraic_coefficients D₀.L ℚ)).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => ⟨_, (mem k).1⟩) fun k => Polynomial.mem_rootSet'.2 ⟨(ω.charpoly_monic.map _).ne_zero,
      Subtype.ext ((Polynomial.aeval_algHom_apply (eval_two_relation_of_algebraic_coefficients D₀.L ℚ).val _ _).symm.trans (mem k).2)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  replace z : τ^[k] ω = τ^[k] (τ^[m + 1] ω) := (congrArg Subtype.val z).trans (Function.iterate_add_apply τ k (m + 1) ω)
  let Λ : AddSubgroup (transform_compatible D₀.n ℚ) :=
    { carrier := {A | ∃ k : ℕ, p ^ k • A ∈ matrix_degree_condition_1 _}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by
        rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm]; exact add_mem (nsmul_mem a _) (nsmul_mem b _)⟩
      neg_mem' := fun ⟨k, a⟩ => ⟨k, by rw [smul_neg]; exact neg_mem a⟩ }
  have := exists_intertwining_endomorphism Λ (fun A => ?_) (fun A o => ?_) ω τ.toLinearMap (fun A ⟨k, o⟩ => ⟨((p : ℚ) ^ i)⁻¹ • ((S * A - A * S) * g₁),
    ⟨i + (k + j), ?_⟩, eq_of_nsmul_eq_of_pos (pow_pos p0 i) ?_⟩) (m + 1) m.succ_pos ((Module.End.pow_apply _ _ _).trans (τ.injective.iterate k z).symm)
  · rw [← show g₀ * ω * g₁ * g₀ = _ from congrArg (· * g₀) ((hτ ω).symm.trans this), mul_assoc, e', mul_one]
  · exact ⟨(∏ x : _ × _, (A x.1 x.2).den : ℕ), Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _), 0, by
      rw [pow_zero, one_smul, Nat.cast_smul_eq_nsmul]
      exact smul_mem_of_den_dvd fun a b => Finset.dvd_prod_of_mem (fun x : _ × _ => (A x.1 x.2).den) (Finset.mem_univ (a, b))⟩
  · ext a b
    by_contra n
    obtain ⟨l, B, hB⟩ := o (A a b).num.natAbs
    have : (3 ^ (A a b).num.natAbs : ℤ) * (B a b * (A a b).den) = p ^ l * (A a b).num := by
      have := congrFun (congrFun hB a) b
      simp only [RingHom.mapMatrix_apply, map_apply, eq_intCast, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, inv_pow] at this
      qify
      rw [this, ← Rat.mul_den_eq_num]; push_cast; field_simp
    have := Int.natAbs_dvd_natAbs.2 ((Nat.isCoprime_iff_coprime.2 c.symm).pow.dvd_of_dvd_mul_left (Dvd.intro _ this))
    rw [Int.natAbs_pow] at this
    exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Rat.num_ne_zero.2 n)) this).not_gt (Nat.lt_pow_self (by decide))
  · rw [pow_add, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ (p ^ i), Nat.cast_pow, smul_inv_smul₀ (by positivity), pow_add,
      ← smul_mul_smul_comm, smul_sub, ← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem (sub_mem (mul_mem hS o) (mul_mem o hS)) h1
  · rw [smul_add, smul_comm _ 9, ← Nat.cast_smul_eq_nsmul ℚ (p ^ i) (_ • _), Nat.cast_pow, smul_inv_smul₀ (by positivity),
      ← smul_mul_assoc, smul_sub, ← smul_mul_assoc 9, ← mul_smul_comm 9, ← h, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      smul_mul_assoc, ← smul_add]
    refine congrArg _ ((hτ A).trans ?_)
    simp [sub_mul, mul_sub, mul_assoc, e]
theorem symplectic_similitude_product_transport (b : bounded_presentation_embedding D₀ D α M Y) (a : D₀.Hom D₀ g₀) (h : g * α = α * g₀) (c : ∀ ω ∈ matrix_sequence_congruence D, ω * g = g * ω) (e : g * g' = 1) :
    D.OrderedFamilyIso D g := by
  have cm : ∀ {A B : transform_compatible D.n ℚ}, (∀ ω ∈ matrix_sequence_congruence D, ω * A = A * ω) → (∀ ω ∈ matrix_sequence_congruence D, ω * B = B * ω) → ∀ ω ∈ matrix_sequence_congruence D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have hm : SurjectiveParabolicLieEndomorphism D.L g := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ g ∘ₗ matrix_to_derivation_polynomial D.L ℚ)
      (LinearMap.mulRight ℚ g ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ g.mulVecLin)) fun ω w x => by
    change g * ad D.L ℚ _ = ad D.L ℚ (g *ᵥ _) * g
    rw [mulVec_mulVec _ g, ← c ω w, ← mulVec_mulVec, (conjugate_commutation_criterion w).ad, (conjugate_commutation_criterion w).ad, ← mul_assoc, ← c ω w, mul_assoc, mul_assoc]
    refine congrArg _ (lift_unique_of_jacobian b (cm c fun _ w => w _) (cm (fun _ w => w _) c) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h, Matrix.mul_assoc, a.1, Matrix.mul_assoc, h,
      mulVec_mulVec, h, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have frame_residual : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have m := b.2.2.2.1 _ frame_residual
  have I : Is D.L D.L (exists_positive_trace_ratio g) (exists_positive_trace_ratio g') := ⟨by rw [← matrix_transform_mul_1, e, trace_ratio_one], fun x => by
      induction (mem_derivation_residue_set_top : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, hm, matrix_transform_mul_1]
      | zero => simp [ad_zero_2]
      | add x z _ _ a b => rw [mulVec_add, ad_add_3, ad_add_3, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  refine ⟨exists_adjoin_coeffs_of_valuation_cover.2 (IsUnit.of_mul_eq_one _ e), rfl, hm, fun x o => I.prime_quotient_substitution_relations (a := aeval_eq_zero_iff_of_prime_relation α D₀.y₀) ?_ (mem_homogeneous_system_1 m) ((orbit_eq_of_mem m).ge o)⟩
  change exists_positive_trace_ratio g *ᵥ exists_positive_trace_ratio α *ᵥ D₀.y₀ ∈ D.X
  rw [mulVec_mulVec, ← matrix_transform_mul_1, h, matrix_transform_mul_1, ← mulVec_mulVec]
  exact b.2.2.2.1 _ (a.2 _ frame_residual)
theorem rat_cast_int_mul_vec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (x : complex_coordinate_condition b ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ x) = A.map (Int.cast : ℤ → ℚ) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x :=
  funext (RingHom.map_mulVec (Int.castRingHom ℚ) A x)
theorem exists_kernel_vector_or_bounded_multiplier (d : ∀ i j, (α i j).den ∣ M)
    (sp : ∀ a, (M : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}) (q : ℚ)
    (c : ∀ ω ∈ matrix_sequence_congruence D, ω * g = g * ω) (h : q • g * α = α * S) (hS : S ∈ matrix_degree_condition_1 _) : M ^ 2 • q • g ∈ matrix_degree_condition_1 _ := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (M : ℚ) • α := by
    choose c hc using d
    exact ⟨.of fun i j => (α i j).num * c i j, Matrix.ext fun i j => by
      rw [Matrix.smul_apply, hc i j]; simp [← Rat.mul_den_eq_num]; ring⟩
  have k : ∀ v ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}, ∃ b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b = (M : ℚ) • (q • g) *ᵥ v :=
    fun v wed_100 => by
    induction wed_100 using Submodule.span_induction with
    | mem v wed_100 =>
      obtain ⟨z, x, w, rfl⟩ := wed_100
      have hz : ∀ i, z * D.L.c i = D.L.c i * z := fun i => mulVec_injective (funext fun b => by
        simpa [ad, Pi.single_apply, show (D.L.c i).map Int.cast = D.L.c i from rfl] using (w (Pi.single i 1) trivial).2 b trivial)
      have : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z ∈ matrix_sequence_congruence D := fun a => by
        simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        exact Finset.sum_congr rfl fun i _ => congrArg _ ((map_mul (finite_type_countable_fibre_relations _) _ _).symm.trans
          ((congrArg _ (hz i)).trans (map_mul (finite_type_countable_fibre_relations _) _ _)))
      refine ⟨z *ᵥ A *ᵥ S *ᵥ x, ?_⟩
      rw [rat_cast_int_mul_vec, rat_cast_int_mul_vec, rat_cast_int_mul_vec, hA, smul_mulVec, mulVec_smul, mulVec_mulVec _ (q • g), smul_mul_assoc, ← c _ this,
        ← mul_smul_comm, ← mulVec_mulVec, mulVec_mulVec _ (q • g), h, ← mulVec_mulVec]; rfl
    | zero => exact ⟨0, funext fun _ => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩
    | add u v _ _ a b =>
      obtain ⟨⟨a, a1⟩, b, evr_100⟩ := And.intro a b
      exact ⟨a + b, by rw [mulVec_add, smul_add, ← a1, ← evr_100]; exact funext fun _ => Int.cast_add _ _⟩
    | smul r v _ a =>
      obtain ⟨a, a1⟩ := a
      exact ⟨r • a, by rw [mulVec_smul, smul_comm, ← a1]; exact funext fun _ => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩
  choose b hb using fun j => k _ (sp (Pi.single j 1))
  refine ⟨.of fun i j => b j i, Matrix.ext fun i j => (congrFun (hb j) i).trans ?_⟩
  rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) = Pi.single j 1 from funext fun l => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]]
  simp [mulVec_smul]; ring
theorem matrix_lattice_of_coprime_level (s : valuative_differential_condition D₀) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (b : bounded_presentation_embedding D₀ D α M Y) (d : ∀ i j, (α i j).den ∣ M)
    (sp : ∀ a, (M : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}) (c : M.Coprime p)
    (a : D₀.OrderedFamilyIso D₀ g₀) (h0 : p ^ j • g₀ ∈ matrix_degree_condition_1 _) (h1 : p ^ j • g₀⁻¹ ∈ matrix_degree_condition_1 _) (hS : S ∈ matrix_degree_condition_1 _) (h : p ^ i • (g₀ - 1) = M ^ 3 • S) :
    ∃ g, D.OrderedFamilyIso D g ∧ α * g₀ = g * α ∧ p ^ j • g ∈ matrix_degree_condition_1 _ ∧ p ^ j • g⁻¹ ∈ matrix_degree_condition_1 _ ∧ ∃ T ∈ matrix_degree_condition_1 _, p ^ i • (g - 1) = M • T := by
  have e := ordered_iso_mul_inv a
  have e' := mul_eq_one_comm.1 e
  have Mq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨m, hm⟩ : 9 ∣ M ^ 3 := (show 9 ∣ 3 ^ 3 by decide).trans (pow_dvd_pow_of_dvd lie_word_functional_list 3)
  have n := idempotent_fixed_of_congruence s a.2.2.1 e (c.coprime_dvd_left lie_word_functional_list).symm h1 (nsmul_mem hS m) (by rw [h, hm, mul_smul])
  have one : ∀ {i g₀ S}, (∀ ω ∈ matrix_sequence_congruence D₀, ω * g₀ = g₀ * ω) → p ^ j • g₀ ∈ matrix_degree_condition_1 _ → S ∈ matrix_degree_condition_1 _ → p ^ i • (g₀ - 1) = M ^ 3 • S → ∃ g,
      g * α = α * g₀ ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * g = g * ω) ∧ p ^ j • g ∈ matrix_degree_condition_1 _ ∧ ∃ T ∈ matrix_degree_condition_1 _, p ^ i • (g - 1) = M • T :=
    fun {i g₀ S} n h0 hS h => by
    obtain ⟨_, k⟩ := ext s n
    obtain ⟨g, g1, g2, -⟩ := k D α M Y b
    have t1 := exists_kernel_vector_or_bounded_multiplier d sp (p ^ j : ℕ) g2 (by rw [Matrix.smul_mul, g1, Nat.cast_smul_eq_nsmul, Matrix.mul_smul]) h0
    have t2 := exists_kernel_vector_or_bounded_multiplier (g := g - 1) d sp (((M ^ 3 : ℕ) : ℚ)⁻¹ * (p ^ i : ℕ)) (fun ω w => by rw [mul_sub, sub_mul, g2 ω w]; simp) (by
      rw [Matrix.smul_mul, Matrix.sub_mul, g1, Matrix.one_mul, ← Matrix.mul_one α, Matrix.mul_assoc, ← Matrix.mul_sub,
        ← Matrix.mul_smul, one_mul, mul_smul, Nat.cast_smul_eq_nsmul, h, ← Nat.cast_smul_eq_nsmul ℚ,
        inv_smul_smul₀ (by positivity), Matrix.mul_one]) hS
    have matrix_submodule_bound_combined : p ^ i • (g - 1) = M • M ^ 2 • (((M ^ 3 : ℕ) : ℚ)⁻¹ * (p ^ i : ℕ)) • (g - 1) := by
      simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 1; push_cast; field_simp
    rw [Nat.cast_smul_eq_nsmul] at t1
    obtain ⟨T, u1, mem_subfield_of_algebraic_sequence⟩ := idempotent_component_hom.Q.eventually_distance_bound_of_rationality t1 (nsmul_mem (add_mem (nsmul_mem t2 M) (nsmul_mem (one_mem _) (p ^ i))) (p ^ j))
      (c.pow 2 i) (by rw [← matrix_submodule_bound_combined, ← smul_add, sub_add_cancel, smul_comm, smul_comm (p ^ i)])
    exact ⟨g, g1, g2, eq_of_nsmul_eq_of_pos (pow_pos M0 2) mem_subfield_of_algebraic_sequence ▸ u1, _, t2, matrix_submodule_bound_combined⟩
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := one n h0 hS h
  obtain ⟨g', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := one (i := j + i) (fun ω w => by
    rw [← one_mul (ω * _), ← e', mul_assoc, ← mul_assoc g₀, ← n ω w, mul_assoc, e, mul_one]) h1 (neg_mem (mul_mem h1 hS)) (by
    rw [smul_neg, ← mul_smul_comm, ← h, smul_mul_smul_comm, ← pow_add, ← smul_neg, mul_sub, e', mul_one, neg_sub])
  have gg : g * g' = 1 := lift_unique_of_jacobian b (fun ω w => by rw [← mul_assoc, g2 ω w, mul_assoc, mul_106 ω w, mul_assoc]) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, e, Matrix.mul_one, Matrix.one_mul])
  exact ⟨g, symplectic_similitude_product_transport b a.2.2 g1 g2 gg, g1.symm, lift_compatibility_of_intertwining, inv_eq_right_inv gg ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection, level_subgroup_of_matrix_and_polynomial⟩

theorem polynomial_evaluation_condition_holds_8 : subspace_divisor_intertwining_condition := fun D₀ D n X Γ M A s ⟨_, _, lv, _, _, _, _, Y, _, _, hA⟩ α m => by
  obtain ⟨b, d, -, sp⟩ := hA α m
  refine ⟨fun γ h => ?_, fun p E pp c g₀ h => ?_⟩
  · obtain ⟨S, s1, s2⟩ := congruent_one_of_intertwining (exists_entry_sub_one_eq_mul h)
    obtain ⟨g, g1, g2, -, -, T, t1, t2⟩ := matrix_lattice_of_coprime_level (i := 0) (j := 0) s lv.1 lv.2.1 b d sp M.coprime_one_right (congruence_subgroup_decomposition h)
      (nsmul_mem (idempotent_component_hom.Q.exists_factorial_unit_threshold_of_std γ) _) (inv_eq_right_inv (idempotent_component_hom.Q.factor_mul_inv γ) ▸ nsmul_mem (idempotent_component_hom.Q.exists_factorial_unit_threshold_of_std γ⁻¹) _) s1
      ((one_smul _ _).trans (sub_eq_of_eq_add' s2))
    obtain ⟨γ', a, rfl⟩ := exists_witness_of_equiv_pullbacks g1 t1 (eq_add_of_sub_eq' ((one_smul ℕ _).symm.trans t2))
    exact ⟨γ', a, g2⟩
  obtain ⟨j, l, exi_145⟩ := h.2.1
  obtain ⟨i, S, s1, s2⟩ := idempotent_component_hom.Q.equiv_iff_entrywise_congruent.1 h.2.2
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, t⟩ := matrix_lattice_of_coprime_level s lv.1 lv.2.1 b d sp c (idempotent_component_hom.Q.ordered_iso_of_subspace_divisor h) (idempotent_component_hom.Q.ideal_point_iff_norm_bounds.1 exi_145).2.2.1 (idempotent_component_hom.Q.ideal_point_iff_norm_bounds.1 exi_145).2.2.2 s1 s2
  exact ⟨g, ⟨g1.2.2, ⟨j, l, idempotent_component_hom.Q.ideal_point_iff_norm_bounds.2 ⟨exi_145.1, (Z.Ari_100.is_unit_det_of_ordered_family_iso g1).ne_zero, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩⟩, idempotent_component_hom.Q.equiv_iff_entrywise_congruent.2 ⟨i, t⟩⟩, g2⟩

end finite_scale_index.IntegralFieldExtensions_4.X
